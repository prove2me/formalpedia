-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_signed_mean_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T19:33:07.747173+00:00
-- url     : https://prove2.me/submissions/f89c6dac-1291-442e-a632-8ef5f4a4fcf8

import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Theorems.hex_c5.hex_d0.Thm_section5_boolCircuit_reversible_compile

open QAlgorithms QuantumLTF.Membership Thm49Primitives Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private noncomputable def fillOn {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (i : Fin m) : Bool :=
  if h : i ∈ Set.range e then x h.choose else y i

private theorem fillOn_inside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (j : Fin n) : fillOn e y x (e j) = x j := by
  classical
  unfold fillOn
  let h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [dif_pos h,e.injective h.choose_spec]

private theorem fillOn_outside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) {i : Fin m} (h : i ∉ Set.range e) : fillOn e y x i = y i := by
  classical
  exact dif_neg h

private noncomputable def fillEmb {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m) :
    Qubits n ↪ Qubits m where
  toFun := fillOn e y
  inj' _ _ h := by
    funext j
    simpa only [fillOn_inside] using congrFun h (e j)

private theorem fillOn_range {n m : ℕ} (e : Fin n ↪ Fin m) (y z : Qubits m) :
    z ∈ Set.range (fillEmb e y) ↔ ∀ i ∉ Set.range e, y i = z i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact (fillOn_outside e y x hi).symm
  · intro h
    refine ⟨z ∘ e, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact fillOn_inside e y (z ∘ e) j
    · exact (fillOn_outside e y (z ∘ e) hi).trans (h i hi)

private theorem embed_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (embedOp U e) ψ y = act U (WithLp.toLp 2 fun x => ψ (fillEmb e y x)) (y ∘ e) := by
  classical
  change (∑ z, embedOp U e y z * ψ z) = ∑ x, U (y ∘ e) x * ψ (fillEmb e y x)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (fillEmb e y)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have H : ∀ i ∉ Set.range e, y i = fillEmb e y x i :=
      (fillOn_range e y _).mp ⟨x,rfl⟩
    have H' : (fillEmb e y x : Qubits m) ∘ e = x := funext (fillOn_inside e y x)
    rw [embedOp,Matrix.of_apply,if_pos H,H']
  · intro z _ h
    have H : z ∉ Set.range (fillEmb e y) := by simpa using h
    rw [embedOp,Matrix.of_apply,if_neg (mt (fillOn_range e y z).mpr H),zero_mul]

private theorem embed_preserves_outside {n m q : ℕ} (e : Fin n ↪ Fin m) (tag : Fin q ↪ Fin m)
    (h : ∀ i, tag i ∉ Set.range e) (C : Circuit gates12 n) (y z : Qubits m)
    (hbad : y ∘ tag ≠ z ∘ tag) :
    Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e)) y z = 0 := by
  rw [map_unitary,embedOp,Matrix.of_apply]
  apply if_neg
  intro H
  exact hbad (funext fun j => H (tag j) (h j))

private theorem ket_coordinate {n : ℕ} (C : Circuit gates12 n) (y z : Qubits n) :
    act C.unitary (ket z) y = C.unitary y z := by
  classical
  change (∑ j, C.unitary y j * (ket z : EuclideanSpace ℂ _) j) = _
  simp [ket,mul_ite]

private theorem act_embed_ket {n m : ℕ} (e : Fin n ↪ Fin m) (C : Circuit gates12 n) (y z : Qubits m) :
    act (Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e))) (ket z) y =
      if ∀ i ∉ Set.range e, y i = z i then act C.unitary (ket (z ∘ e)) (y ∘ e) else 0 := by
  rw [ket_coordinate, map_unitary, embedOp, Matrix.of_apply]
  simp only [ket_coordinate]
private theorem invert_eq {n : ℕ} (C : Circuit gates12 n) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons G C ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]

private theorem embed_to_exact {n m : ℕ} (e : Fin n ↪ Fin m)
    (C : Circuit gates12 n) : ∀ x y, (∀ i ∉ Set.range e, x i = y i) →
      Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e)) x y =
      C.unitary (x ∘ e) (y ∘ e) := by
  intro x y h
  rw [map_unitary,embedOp,Matrix.of_apply,if_pos h]

private theorem matrix_of_toffoli :
    section5_toffoli_gate.mat = toffoliMat := by
  classical
  change (section5_toffoli_gate.mat : Matrix (Qubits 3) (Qubits 3) ℂ) = toffoliMat
  apply Matrix.ext
  intro (y : Qubits 3) (z : Qubits 3)
  have E : y = ![z 0, z 1, xor (z 2) (z 0 && z 1)] ↔
      y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i <;> simp [h₀,h₁,h₂]
  change (if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0 : ℂ) = _
  unfold toffoliMat permMat
  simp [E]

private theorem realize_rev_gate {m : ℕ} (g : GateApp gatesRev m) :
    ∃ C : Circuit gates12 m, C.size ≤ 5 ∧ C.unitary = embedOp g.gate.mat g.wires ∧
      ∀ x : Qubits m, ∃ y, act C.unitary (ket x) = ket y := by
  classical
  rcases g with ⟨g,hg,e⟩
  have hg' : g = Gate.ofMatrix1 pauliX ∨ g = Gate.ofMatrix2 cnot ∨ g = section5_toffoli_gate := by
    simpa [gatesRev,section5_toffoli_gate] using hg
  rcases hg' with rfl | rfl | rfl
  · change Fin 1 ↪ Fin m at e
    have H : e = wire1Emb (e 0) := by
      ext i
      fin_cases i
      rfl
    refine ⟨(pauliXGate (e 0)).toCircuit,by simp [pauliXGate,Circuit.size,LayeredCircuit.toCircuit,LayeredCircuit.single],?_,?_⟩
    · change (pauliXGate (e 0)).unitary = _
      rw [H]
      rw [pauliXGate,LayeredCircuit.single_unitary]
      rfl
    · intro x
      exact ⟨_,act_pauliXGate_ket _ _⟩
  · change Fin 2 ↪ Fin m at e
    have h : e 0 ≠ e 1 := fun H => (by decide : (0:Fin 2) ≠ 1) (e.injective H)
    have H : e = wire2Emb (e 0) (e 1) h := by ext i; fin_cases i <;> rfl
    refine ⟨(cnotGate (e 0) (e 1) h).toCircuit,
      by simp [cnotGate,Circuit.size,LayeredCircuit.toCircuit,LayeredCircuit.single],?_,?_⟩
    · change (cnotGate (e 0) (e 1) h).unitary = _
      rw [cnotGate,LayeredCircuit.single_unitary]
      change embedOp (Gate.ofMatrix2 cnot).mat (wire2Emb (e 0) (e 1) h) = _
      rw [← H]
    · intro x
      exact ⟨_,act_cnotGate_ket _ _ _ _⟩
  · change Fin 3 ↪ Fin m at e
    have h₀₁ : e 0 ≠ e 1 := fun H => (by decide : (0:Fin 3) ≠ 1) (e.injective H)
    have h₀₂ : e 0 ≠ e 2 := fun H => (by decide : (0:Fin 3) ≠ 2) (e.injective H)
    have h₁₂ : e 1 ≠ e 2 := fun H => (by decide : (1:Fin 3) ≠ 2) (e.injective H)
    have H : e = wire3Emb (e 0) (e 1) (e 2) h₀₁ h₀₂ h₁₂ := by ext i; fin_cases i <;> rfl
    let T := toffoliOn (e 0) (e 1) (e 2) h₀₁ h₀₂ h₁₂
    have Hs : T.toCircuit.size = 5 := toffoliOn_size _ _ _ _ _ _
    refine ⟨T.toCircuit,Hs.le,?_,?_⟩
    · change T.unitary = embedOp section5_toffoli_gate.mat e
      unfold T toffoliOn
      rw [LayeredCircuit.mapWires_unitary,toffoli3_unitary,matrix_of_toffoli,← H]
      rfl
    · intro x
      exact ⟨_,act_toffoliOn_ket _ _ _ _ _ _ _⟩

private theorem realize_rev_circuit {m : ℕ} (C : Circuit gatesRev m) :
    ∃ V : Circuit gates12 m, V.size ≤ 5*C.size ∧ V.unitary = C.unitary ∧
      ∀ x : Qubits m, ∃ y, act V.unitary (ket x) = ket y := by
  induction C with
  | nil => exact ⟨[],by simp [Circuit.size],rfl,fun x => ⟨x,by rw [circuit_unitary_nil,act_one]⟩⟩
  | cons g rest ih =>
    obtain ⟨V,hV,hVu,hVa⟩ := realize_rev_gate g
    obtain ⟨W,hW,hWu,hWa⟩ := ih
    refine ⟨V++W,?_,?_,?_⟩
    · simp only [Circuit.size,List.length_append,List.length_cons] at *
      omega
    · rw [circuit_unitary_append,hVu,hWu,circuit_unitary_cons]
    · intro x
      obtain ⟨y,hy⟩ := hVa x
      obtain ⟨z,hz⟩ := hWa y
      exact ⟨z,by rw [circuit_unitary_append,act_mul,hy,hz]⟩

private theorem ket_global_phase {m : ℕ} (i : Fin m) (x : Qubits m) :
    act (Circuit.unitary [pauliZApp i]) (ket x) =
      (if x i then (-1:ℂ) else 1) • ket x := by
  classical
  ext y
  rw [ket_coordinate,circuit_unitary_cons,circuit_unitary_nil,one_mul]
  change embedOp (gate1App pauliZ pauliZ_mem_unitaryGroup i).gate.mat
    (gate1App pauliZ pauliZ_mem_unitaryGroup i).wires y x = _
  rw [embedOp_gate1App_entry]
  change _ = (if x i then (-1:ℂ) else 1)*(ket x : EuclideanSpace ℂ _) y
  by_cases hh : y = x
  · subst y
    rw [if_pos (fun _ _ => rfl)]
    cases h : x i <;> simp [h,pauliZ,ket]
  · have H : ¬ (∀ a, a ≠ i → y a = x a) ∨ y i ≠ x i := by
      by_cases h : y i = x i
      · left
        intro F
        exact hh (funext fun j => if hj : j = i then by simpa [hj] using h else F j hj)
      · exact Or.inr h
    rcases H with h | h
    · simp [h,ket,hh]
    · split_ifs <;> simp [pauliZ,Matrix.diagonal_apply_ne _ h,ket,hh]

theorem oscillator_compile_bool_phase {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed) :
    ∃ A : Circuit gates12 (n+C.size),
      A.size ≤ 30*C.size+1 ∧
      (∀ y z : Qubits (n+C.size), y ≠ z → A.unitary y z = 0) ∧
      ∀ x : Qubits n,
        act A.unitary (ket (Fin.append x (fun _ : Fin C.size => false))) =
          (if C.eval x 0 then (-1:ℂ) else 1) • ket (Fin.append x (fun _ : Fin C.size => false)) := by
  classical
  obtain ⟨c,out,hc,hout⟩ := section5_boolCircuit_reversible_compile C hC
  obtain ⟨V,hV,hVu,hVa⟩ := realize_rev_circuit c
  let W := section5_elementary_adjoint V
  let P : Circuit gates12 (n+C.size) := (V++[pauliZApp (out 0)])++W
  have H (x y : Qubits (n+C.size)) (h : act V.unitary (ket x) = ket y) :
      act P.unitary (ket x) = (if y (out 0) then (-1:ℂ) else 1) • ket x := by
    unfold P
    rw [circuit_unitary_append,circuit_unitary_append,act_mul,act_mul,h,ket_global_phase,act_smul,← h,← act_mul]
    change _ • act (W.unitary*V.unitary) (ket x) = _
    have H' := Matrix.mem_unitaryGroup_iff'.mp (circuit_unitary_mem_unitaryGroup V)
    have hw : W.unitary = star V.unitary := by
      unfold W section5_elementary_adjoint
      rw [← List.map_reverse, invert_eq]
    rw [hw,H',act_one]
  refine ⟨P,?_,?_,?_⟩
  · have hW : W.size = V.size := by simp [W,section5_elementary_adjoint,Circuit.size]
    have hP : P.size = V.size+1+W.size := by simp [P,Circuit.size,List.length_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    omega
  · intro y z h
    obtain ⟨r,hr⟩ := hVa z
    have T := congrFun (congrArg (fun u : EuclideanSpace ℂ _ => u.ofLp) (H z r hr)) y
    change act P.unitary (ket z) y = (if r (out 0) then (-1:ℂ) else 1)*(ket z : EuclideanSpace ℂ _) y at T
    rw [ket_coordinate] at T
    simpa [ket,h,PiLp.single_apply] using T
  · intro x
    obtain ⟨z,hz,he⟩ := hout x
    rw [← hVu] at hz
    rw [H _ _ hz,he]
private def signWire (n b a : ℕ) : Fin b ↪ Fin ((n+b)+a) :=
  ⟨fun j => (Fin.natAdd n j).castAdd a,fun i j h => by
    have H := congrArg Fin.val h
    change n+i.val=n+j.val at H
    exact Fin.ext (by omega)⟩

private def signInput (n b a : ℕ) (x : Qubits n) (r : Qubits b) : Qubits ((n+b)+a) :=
  Fin.append (Fin.append x r) (fun _ : Fin a => false)

private theorem signInput_inside {n b a : ℕ} (x : Qubits n) (r : Qubits b) :
    signInput n b a x r ∘ signWire n b a = r := by
  funext j
  change Fin.append (Fin.append x r) (fun _ : Fin a => false) ((Fin.natAdd n j).castAdd a) = r j
  rw [Fin.append_left,Fin.append_right]

private theorem signInput_outside {n b a : ℕ} (x : Qubits n) (u v : Qubits b)
    (i : Fin ((n+b)+a)) (hi : i ∉ Set.range (signWire n b a)) :
    signInput n b a x u i = signInput n b a x v i := by
  revert hi
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro H
    change Fin.append (Fin.append x u) (fun _ : Fin a => false) (j.castAdd a) =
      Fin.append (Fin.append x v) (fun _ : Fin a => false) (j.castAdd a)
    simp only [Fin.append_left]
    change Fin.append x u j = Fin.append x v j
    revert H
    refine Fin.addCases (fun l _ => ?_) (fun l HL => ?_) j
    · simp [Fin.append_left]
    · exfalso
      exact HL ⟨l,rfl⟩
  · intro _
    simp [signInput,Fin.append_right]

private theorem signInput_fill {n b a : ℕ} (x : Qubits n) (u v : Qubits b) :
    fillEmb (signWire n b a) (signInput n b a x u) v = signInput n b a x v := by
  funext i
  by_cases h : i ∈ Set.range (signWire n b a)
  · obtain ⟨j,rfl⟩ := h
    exact (fillOn_inside _ _ _ _).trans (congrFun (signInput_inside x v) j).symm
  · exact (fillOn_outside _ _ _ h).trans (signInput_outside x u v _ h)

private theorem hadamardN_firstColumn (b : ℕ) (z : Qubits b) :
    hadamardN b z (fun _ => false) = ((((Real.sqrt 2)⁻¹)^b : ℝ):ℂ) := by
  have H : dotBits (fun _ => false) z = false := by
    unfold dotBits
    simp only [Bool.false_and]
    change (∑ _ : Fin b, (0:Bool)) = 0
    exact Finset.sum_const_zero
  simp [hadamardN,H]

private theorem hadamardN_firstRow (b : ℕ) (z : Qubits b) :
    hadamardN b (fun _ => false) z = ((((Real.sqrt 2)⁻¹)^b : ℝ):ℂ) := by
  have H : dotBits z (fun _ => false) = false := by
    unfold dotBits
    simp only [Bool.and_false]
    change (∑ _ : Fin b, (0:Bool)) = 0
    exact Finset.sum_const_zero
  simp [hadamardN,H]

private theorem hadamard_scale_sq (b : ℕ) :
    ((((Real.sqrt 2)⁻¹)^b : ℝ):ℂ)^2 = (((2:ℝ)^b:ℝ):ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv]
  congr 1
  rw [← pow_mul, mul_comm b 2,pow_mul,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),inv_pow]

set_option maxHeartbeats 3500000 in
theorem solution {n b : ℕ} (C : BoolCircuit (n+b) 1) (hC : C.WellFormed) :
    ∃ A : Circuit gates12 ((n+b)+C.size), A.size ≤ 30*C.size+1+2*b ∧
      (∀ y z : Qubits ((n+b)+C.size),
        y ∘ (Fin.castAddEmb b).trans (Fin.castAddEmb C.size) ≠
          z ∘ (Fin.castAddEmb b).trans (Fin.castAddEmb C.size) → A.unitary y z = 0) ∧
      ∀ x : Qubits n,
        act A.unitary (ket (signInput n b C.size x (fun _ => false))) (signInput n b C.size x (fun _ => false)) =
          (((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b, if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1) := by
  classical
  obtain ⟨P,hP,hdiag,hPhase⟩ := oscillator_compile_bool_phase C hC
  let H : Circuit gates12 b := (hadamardLayer b).toCircuit
  let U : Circuit gates12 ((n+b)+C.size) := H.map (Thm49Primitives.GateApp.mapWires (signWire n b C.size))
  let A : Circuit gates12 ((n+b)+C.size) := (U++P)++U
  have Hsz : U.size = b := by simpa [U,H,Circuit.size,LayeredCircuit.size] using hadamardLayer_size b
  let e : Fin n ↪ Fin ((n+b)+C.size) := (Fin.castAddEmb b).trans (Fin.castAddEmb C.size)
  let tag (A : Circuit gates12 ((n+b)+C.size)) := ∀ y z : Qubits ((n+b)+C.size),
    y ∘ e ≠ z ∘ e → A.unitary y z = 0
  have hUtag : tag U := by
    apply embed_preserves_outside
    intro i
    rintro ⟨j,h⟩
    have H := congrArg Fin.val h
    change n+j.val=i.val at H
    have := i.isLt
    omega
  have hPtag : tag P := fun y z h => hdiag y z (fun H => h (H ▸ rfl))
  have comp {A B : Circuit gates12 ((n+b)+C.size)} (hA : tag A) (hB : tag B) : tag (A++B) := by
    intro y z h
    rw [circuit_unitary_append,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases H : y ∘ e = w ∘ e
    · rw [hA w z (fun H' => h (H.trans H')),mul_zero]
    · rw [hB y w H,zero_mul]
  refine ⟨A,?_,comp (comp hUtag hPtag) hUtag,?_⟩
  · have HA : A.size = U.size+P.size+U.size := by simp [A,Circuit.size,Nat.add_assoc]
    omega
  · intro x
    let x₀ := signInput n b C.size x (fun _ => false)
    let h : ℂ := ((((Real.sqrt 2)⁻¹)^b : ℝ):ℂ)
    have HU : U.unitary = embedOp (hadamardN b) (signWire n b C.size) := by
      rw [show U.unitary = embedOp H.unitary (signWire n b C.size) from map_unitary _ _]
      exact congrArg (fun M => embedOp M (signWire n b C.size)) (hadamardLayer_unitary b)
    have Hcol (r : Qubits b) : act U.unitary (ket x₀) (signInput n b C.size x r) = h := by
      rw [ket_coordinate,HU,embedOp,Matrix.of_apply]
      have HH : ∀ i ∉ Set.range (signWire n b C.size),
          signInput n b C.size x r i = x₀ i := signInput_outside x r _
      rw [if_pos HH]
      change hadamardN b (signInput n b C.size x r ∘ signWire n b C.size)
        (signInput n b C.size x (fun _ => false) ∘ signWire n b C.size) = h
      rw [signInput_inside,signInput_inside,hadamardN_firstColumn]
    have Hp (r : Qubits b) : act P.unitary (act U.unitary (ket x₀)) (signInput n b C.size x r) =
        (if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1)*h := by
      let y := signInput n b C.size x r
      change (∑ z, P.unitary y z * act U.unitary (ket x₀) z) = _
      rw [Finset.sum_eq_single y]
      · rw [show P.unitary y y = (if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1) by
          have HH := congrFun (congrArg (fun v : EuclideanSpace ℂ _ => v.ofLp) (hPhase (Fin.append x r))) y
          change act P.unitary (ket y) y = (if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1)*(ket y : EuclideanSpace ℂ _) y at HH
          rw [ket_coordinate] at HH
          simpa [ket] using HH,Hcol]
      · intro z _ hh
        rw [hdiag _ _ (Ne.symm hh),zero_mul]
      · simp
    change act (Circuit.unitary ((U++P)++U)) (ket x₀) x₀ = _
    rw [circuit_unitary_append,circuit_unitary_append,act_mul,act_mul]
    conv_lhs => arg 1; arg 1; rw [HU]
    rw [embed_fiber]
    change act (hadamardN b) (WithLp.toLp 2 _) (signInput n b C.size x (fun _ => false) ∘ signWire n b C.size) = _
    rw [signInput_inside]
    change (∑ r : Qubits b, hadamardN b (fun _ => false) r *
      act P.unitary (act U.unitary (ket x₀)) (fillEmb (signWire n b C.size) x₀ r)) = _
    have E : (∑ r : Qubits b, hadamardN b (fun _ => false) r *
        act P.unitary (act U.unitary (ket x₀)) (fillEmb (signWire n b C.size) x₀ r)) =
        ∑ r : Qubits b, h*(if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1)*h := by
      apply Finset.sum_congr rfl
      intro r _
      have H : fillEmb (signWire n b C.size) x₀ r = signInput n b C.size x r := signInput_fill x _ r
      rw [H,Hp,hadamardN_firstRow]
      change h*((if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1)*h) = _
      ring
    rw [E,← hadamard_scale_sq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change h*(if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1)*h = _
    ring
