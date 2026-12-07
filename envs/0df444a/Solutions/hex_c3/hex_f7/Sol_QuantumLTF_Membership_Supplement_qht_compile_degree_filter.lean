-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_compile_degree_filter
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T15:18:18.128478+00:00
-- url     : https://prove2.me/submissions/aba6d0d9-eeec-45ac-9dcc-a497af601d44

import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Theorems.hex_cc.hex_34.Thm_QuantumLTF_Membership_Supplement_qht_phase_filter_circuit
import Theorems.hex_3a.hex_ef.Thm_QuantumLTF_Membership_Supplement_qht_sample_clock_swap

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

open QAlgorithms QuantumLTF.Membership Thm49Primitives Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

private def xorWire {N : ℕ} (u v : Fin N) (z : Qubits N) (i : Fin N) : Bool :=
  if i = v then Bool.xor (z v) (z u) else z i

private theorem flip_inverse {N : ℕ} {u v : Fin N} (h : u ≠ v) (x : Qubits N) :
    xorWire u v (xorWire u v x) = x := by
  funext i
  by_cases hi : i = v
  · subst i
    have H (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by cases a <;> cases b <;> rfl
    simp [xorWire,h,H]
  · simp [xorWire,hi]

private theorem cnot_entry {N : ℕ} (u v : Fin N) (h : u ≠ v) (y z : Qubits N) :
    Circuit.unitary [cnotApp u v h] y z = if y = xorWire u v z then 1 else 0 := by
  classical
  rw [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  change embedOp (gate2App cnot cnot_mem_unitaryGroup u v h).gate.mat
    (gate2App cnot cnot_mem_unitaryGroup u v h).wires y z = _
  rw [embedOp_gate2App_entry]
  have H : y = xorWire u v z ↔
      (∀ i, i ≠ u → i ≠ v → y i = z i) ∧ y u = z u ∧ y v = Bool.xor (z v) (z u) := by
    constructor
    · intro F
      subst y
      exact ⟨fun i _ hi => if_neg hi,by simp [xorWire,h],by simp [xorWire]⟩
    · rintro ⟨hout,hu,hv⟩
      funext i
      by_cases hi : i = u
      · simpa [hi,xorWire,h] using hu
      by_cases hj : i = v
      · simpa [hj,xorWire] using hv
      simpa [xorWire,hj] using hout i hi hj
  change (if ∀ i, i ≠ u → i ≠ v → y i = z i then
      (if y u = z u ∧ y v = Bool.xor (z v) (z u) then 1 else 0) else 0 : ℂ) = _
  by_cases he : y = xorWire u v z
  · have hh := H.mp he
    rw [if_pos he, if_pos hh.1, if_pos hh.2]
  · rw [if_neg he]
    split_ifs with ho hi
    · exact (he (H.mpr ⟨ho,hi⟩)).elim
    · rfl
    · rfl

private theorem flip_act {N : ℕ} {u v : Fin N} (h : u ≠ v)
    (w : EuclideanSpace ℂ (Qubits N)) (y : Qubits N) :
    act (Circuit.unitary [cnotApp u v h]) w y = w (xorWire u v y) := by
  classical
  change (∑ z, Circuit.unitary [cnotApp u v h] y z * w z) = _
  simp_rw [cnot_entry]
  have E (z : Qubits N) : y = xorWire u v z ↔ z = xorWire u v y := by
    constructor <;> intro H <;> rw [H,flip_inverse h]
  simp [E,ite_mul]

private noncomputable def labelXorOn {n N : ℕ} (c t : Fin n ↪ Fin N) (s : List (Fin n)) (z : Qubits N)
    (i : Fin N) : Bool :=
  if h : ∃ j ∈ s, t j = i then Bool.xor (z i) (z (c h.choose)) else z i

private theorem labelXorOn_control {N n : ℕ} (c t : Fin n ↪ Fin N)
    (hct : ∀ i j, c i ≠ t j) (s : List (Fin n)) (x : Qubits N) (i : Fin n) :
    labelXorOn c t s x (c i) = x (c i) := by
  unfold labelXorOn
  rw [dif_neg]
  rintro ⟨j,_,hj⟩
  exact hct i j hj.symm

private theorem labelXorOn_target {N n : ℕ} (c t : Fin n ↪ Fin N)
    (s : List (Fin n)) (z : Qubits N) (i : Fin n) :
    labelXorOn c t s z (t i) = if i ∈ s then Bool.xor (z (t i)) (z (c i)) else z (t i) := by
  unfold labelXorOn
  by_cases hi : i ∈ s
  · let h : ∃ j ∈ s, t j = t i := ⟨i,hi,rfl⟩
    rw [dif_pos h,if_pos hi,t.injective h.choose_spec.2]
  · rw [if_neg hi,dif_neg]
    rintro ⟨j,hj,hji⟩
    exact hi (t.injective hji ▸ hj)

private theorem labelXorOn_out {N n : ℕ} (c t : Fin n ↪ Fin N)
    (s : List (Fin n)) (z : Qubits N) {i : Fin N} (hi : i ∉ Set.range t) :
    labelXorOn c t s z i = z i := by
  unfold labelXorOn
  rw [dif_neg]
  rintro ⟨j,_,hj⟩
  exact hi ⟨j,hj⟩

private theorem labelXorOn_cons {N n : ℕ} (c t : Fin n ↪ Fin N)
    (hct : ∀ i j, c i ≠ t j) {s : List (Fin n)} {j : Fin n} (hj : j ∉ s) (z : Qubits N) :
    xorWire (c j) (t j) (labelXorOn c t s z) = labelXorOn c t (j::s) z := by
  funext i
  by_cases hr : i ∈ Set.range t
  · obtain ⟨l,rfl⟩ := hr
    simp only [xorWire,labelXorOn_target,labelXorOn_control c t hct,List.mem_cons,t.injective.eq_iff]
    by_cases H : l = j
    · subst l
      simp [hj]
    · simp [H]
  · have hne : i ≠ t j := fun H => hr ⟨j,H.symm⟩
    simp only [xorWire,if_neg hne,labelXorOn_out c t _ _ hr]

private theorem labelXorOn_circuit {N n : ℕ} (c t : Fin n ↪ Fin N)
    (hct : ∀ i j, c i ≠ t j) (s : List (Fin n)) (hs : s.Nodup)
    (w : EuclideanSpace ℂ (Qubits N)) (y : Qubits N) :
    act (Circuit.unitary (s.map fun i => cnotApp (c i) (t i) (hct i i))) w y =
      w (labelXorOn c t s y) := by
  induction s generalizing w with
  | nil =>
    simp only [List.map_nil,circuit_unitary_nil,act_one]
    have E : labelXorOn c t [] y = y := by
      funext i
      simp [labelXorOn]
    rw [E]
  | cons j s ih =>
    rw [List.nodup_cons] at hs
    rw [List.map_cons,circuit_unitary_cons,act_mul,ih hs.2]
    have H := flip_act (hct j j) w (labelXorOn c t s y)
    rw [circuit_unitary_cons,circuit_unitary_nil,one_mul] at H
    rw [H,labelXorOn_cons c t hct hs.1]

/-- XOR copies a chosen tag block to a separate block with one CNOT per wire. -/
theorem oscillator_label_xor {N n : ℕ} (c t : Fin n ↪ Fin N)
    (hct : ∀ i j, c i ≠ t j) :
    ∃ C : Circuit gates12 N, C.size = n ∧
      ∀ w : EuclideanSpace ℂ (Qubits N), ∀ y : Qubits N,
        act C.unitary w y =
          w (fun i => if h : i ∈ Set.range t then Bool.xor (y i) (y (c h.choose)) else y i) ∧
        ∀ j : Fin n, (fun i => if h : i ∈ Set.range t then Bool.xor (y i) (y (c h.choose)) else y i) (c j) = y (c j) := by
  classical
  let s := List.finRange n
  let C := s.map fun i => cnotApp (c i) (t i) (hct i i)
  refine ⟨C,by simp [C,s,Circuit.size],?_⟩
  intro w y
  have E : labelXorOn c t s y =
      fun i => if h : i ∈ Set.range t then Bool.xor (y i) (y (c h.choose)) else y i := by
    funext i
    by_cases hi : i ∈ Set.range t
    · rw [dif_pos hi]
      have H := labelXorOn_target c t s y hi.choose
      simpa [hi.choose_spec,s] using H
    · rw [dif_neg hi,labelXorOn_out c t s y hi]
  rw [← E]
  exact ⟨labelXorOn_circuit c t hct s (List.nodup_finRange _) w y,
    labelXorOn_control c t hct s y⟩

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

section Coordinates

variable {I J : Type*} [Fintype I] [Fintype J]

private noncomputable def slice (e : I ↪ J) :
    EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun i => f (e i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private theorem slice_apply (e : I ↪ J) (v : EuclideanSpace ℂ J) (i : I) :
    slice e v i = v (e i) := rfl

private theorem slice_contractive (e : I ↪ J) (v : EuclideanSpace ℂ J) :
    ‖slice e v‖ ≤ ‖v‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [slice_apply]
  classical
  have E := Finset.sum_map (Finset.univ : Finset I) e (fun j => ‖v j‖^2)
  rw [← E]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private noncomputable def zeroExtend (e : I ↪ J) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J := by
  classical
  exact LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun j => if h : j ∈ Set.range e then f h.choose else 0
      map_add' := by
        intro f g
        ext j
        change (if h : j ∈ Set.range e then f h.choose+g h.choose else 0) =
          (if h : j ∈ Set.range e then f h.choose else 0)+(if h : j ∈ Set.range e then g h.choose else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c f
        ext j
        change (if h : j ∈ Set.range e then c*f h.choose else 0) =
          c*(if h : j ∈ Set.range e then f h.choose else 0)
        split_ifs <;> simp }

private theorem zeroExtend_at (e : I ↪ J) (v : EuclideanSpace ℂ I) (i : I) :
    zeroExtend e v (e i) = v i := by
  classical
  change (if h : e i ∈ Set.range e then v h.choose else 0) = _
  let h : e i ∈ Set.range e := ⟨i,rfl⟩
  rw [dif_pos h,e.injective h.choose_spec]

private theorem zeroExtend_off (e : I ↪ J) (v : EuclideanSpace ℂ I) (j : J)
    (hj : j ∉ Set.range e) : zeroExtend e v j = 0 := by
  classical
  change (if h : j ∈ Set.range e then v h.choose else 0) = _
  rw [dif_neg hj]

private theorem zeroExtend_isometric (e : I ↪ J) (v : EuclideanSpace ℂ I) :
    ‖zeroExtend e v‖ = ‖v‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    simp only [zeroExtend_at]
  · intro j _ hj
    rw [zeroExtend_off, norm_zero,zero_pow (by decide)]
    simpa using hj

private noncomputable def asLinear (U : Matrix J J ℂ) :
    EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J :=
  LinearMap.toContinuousLinearMap
    { toFun := act U
      map_add' := by
        intro u v
        ext j
        change (U *ᵥ (u.ofLp+v.ofLp)) j = (U *ᵥ u.ofLp+U *ᵥ v.ofLp) j
        rw [Matrix.mulVec_add]
      map_smul' := by
        intro c v
        ext j
        change (U *ᵥ (c • v.ofLp)) j = (c • (U *ᵥ v.ofLp)) j
        rw [Matrix.mulVec_smul] }

private noncomputable def compression (U : Matrix J J ℂ) (e f : I ↪ J) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  (slice f).comp ((asLinear U).comp (zeroExtend e))

private theorem compression_contract [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (e f : I ↪ J) (v : EuclideanSpace ℂ I) :
    ‖compression U e f v‖ ≤ ‖v‖ := by
  change ‖slice f (act U (zeroExtend e v))‖ ≤ _
  exact (slice_contractive _ _).trans_eq ((act_norm_of_mem_unitaryGroup hU _).trans (zeroExtend_isometric _ _))

private theorem compression_approx (U : Matrix J J ℂ) (e f g : I ↪ J)
    (u v : EuclideanSpace ℂ I) (ε : ℝ)
    (h : ‖act U (zeroExtend e u)-zeroExtend g v‖ ≤ ε) :
    ‖compression U e f u-slice f (zeroExtend g v)‖ ≤ ε := by
  change ‖slice f (act U (zeroExtend e u))-slice f (zeroExtend g v)‖ ≤ ε
  rw [← map_sub]
  exact (slice_contractive _ _).trans h

end Coordinates

private def qreg (q a : ℕ) : (Qubits q × Qubits q × Qubits a) ≃ Qubits (q+(q+a)) where
  toFun p := Fin.append p.1 (Fin.append p.2.1 p.2.2)
  invFun z := (z ∘ Fin.castAddEmb (q+a), (fun j => z (Fin.natAdd q (j.castAdd a))),
    fun j => z (Fin.natAdd q (Fin.natAdd q j)))
  left_inv p := by
    rcases p with ⟨x,y,w⟩
    simp [Function.comp_def,Fin.append_left,Fin.append_right]
  right_inv z := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left _ _ _
    · change Fin.append _ _ (Fin.natAdd q i) = _
      rw [Fin.append_right]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · exact Fin.append_left _ _ _
      · exact Fin.append_right _ _ _

private def startEmbed (q a : ℕ) : Qubits q ↪ Qubits (q+(q+a)) where
  toFun x := qreg q a (x,fun _ => false,fun _ => false)
  inj' _ _ h := congrArg Prod.fst ((qreg q a).injective h)

private def finishEmbed (q a : ℕ) (tag : Qubits q) : Qubits q ↪ Qubits (q+(q+a)) where
  toFun x := qreg q a (tag,x,fun _ => false)
  inj' _ _ h := congrArg (fun p => p.2.1) ((qreg q a).injective h)

private theorem start_extend (q a : ℕ) (v : EuclideanSpace ℂ (Qubits q)) :
    zeroExtend (startEmbed q a) v =
    WithLp.toLp 2 (fun z : Qubits (q+(q+a)) =>
      if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
        v (z ∘ Fin.castAddEmb (q+a)) else 0) := by
  classical
  ext z
  obtain ⟨⟨x,y,w⟩,rfl⟩ := (qreg q a).surjective z
  have E : (∀ j : Fin (q+a), (Fin.append x (Fin.append y w)) (Fin.natAdd q j) = false) ↔
      y = (fun _ => false) ∧ w = (fun _ => false) := by
    simp only [Fin.append_right]
    constructor
    · intro h
      exact ⟨funext (fun i => (Fin.append_left y w i).symm.trans (h (i.castAdd a))),
        funext (fun i => (Fin.append_right y w i).symm.trans (h (Fin.natAdd q i)))⟩
    · rintro ⟨rfl,rfl⟩ i
      refine Fin.addCases ?_ ?_ i
      · exact fun _ => Fin.append_left _ _ _
      · exact fun _ => Fin.append_right _ _ _
  have hx : Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a) = x := funext (Fin.append_left _ _)
  change zeroExtend (startEmbed q a) v (qreg q a (x,y,w)) =
      (if ∀ j : Fin (q+a), (Fin.append x (Fin.append y w)) (Fin.natAdd q j) = false then
        v (Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a)) else 0)
  by_cases hh : y = (fun _ => false) ∧ w = (fun _ => false)
  · obtain ⟨rfl,rfl⟩ := hh
    rw [if_pos (E.mpr ⟨rfl,rfl⟩),hx]
    exact zeroExtend_at (startEmbed q a) v x
  · rw [if_neg (fun h => hh (E.mp h)),zeroExtend_off]
    rintro ⟨i,hi⟩
    have H := (qreg q a).injective hi
    exact hh ⟨(congrArg (fun p => p.2.1) H).symm,(congrArg (fun p => p.2.2) H).symm⟩

private theorem finish_extend (q a k : ℕ) (v : EuclideanSpace ℂ (Qubits q)) :
    zeroExtend (finishEmbed q a (natToBits q k)) v = qhtTagOutput q a k v := by
  classical
  ext z
  obtain ⟨⟨r,x,w⟩,rfl⟩ := (qreg q a).surjective z
  change zeroExtend (finishEmbed q a (natToBits q k)) v (qreg q a (r,x,w)) =
    (if Fin.append r (Fin.append x w) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x w) (Fin.natAdd q (Fin.natAdd q j)) = false) then
      v (fun j => Fin.append r (Fin.append x w) (Fin.natAdd q (j.castAdd a))) else 0)
  have hr : Fin.append r (Fin.append x w) ∘ Fin.castAddEmb (q+a) = r :=
    funext (Fin.append_left _ _)
  rw [hr]
  simp only [Fin.append_right,Fin.append_left]
  have hw : (∀ j : Fin a, w j = false) ↔ w = fun _ => false :=
    ⟨funext, fun h j => congrFun h j⟩
  by_cases h : r = natToBits q k ∧ w = (fun _ => false)
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos ⟨rfl,hw.mpr rfl⟩]
    exact zeroExtend_at (finishEmbed q a _) v x
  · rw [if_neg (fun H => h ⟨H.1,hw.mp H.2⟩),zeroExtend_off]
    rintro ⟨i,hi⟩
    have H := (qreg q a).injective hi
    exact h ⟨(congrArg Prod.fst H).symm,(congrArg (fun p => p.2.2) H).symm⟩

private theorem compressed_tag (q a : ℕ) (r t : Qubits q) (u : EuclideanSpace ℂ (Qubits q)) :
    slice (finishEmbed q a r) (zeroExtend (finishEmbed q a t) u) = if r = t then u else 0 := by
  classical
  ext x
  rw [slice_apply]
  by_cases h : r = t
  · subst r
    rw [if_pos rfl,zeroExtend_at]
  · rw [if_neg h,zeroExtend_off]
    · rfl
    · rintro ⟨i,hi⟩
      exact h (congrArg Prod.fst ((qreg q a).injective hi)).symm

private theorem bits_index_injective (q : ℕ) {j k : ℕ} (hj : j < 2^q) (hk : k < 2^q) :
    natToBits q j = natToBits q k ↔ j = k := by
  constructor
  · intro h
    have H := congrArg (fun z => (bitsEquivFin q z).val) h
    simpa [natToBits,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using H
  · rintro rfl
    rfl

theorem oscillator_select_degree (q a : ℕ) (k : ℕ) (hk : k < 2^q)
    (C : Circuit gates12 (q+(q+a))) (ε : ℝ)
    (hC : ∀ j : ℕ, j < 2^q → (j:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
      let ψ := discreteHermiteKet q j
      ‖act C.unitary (zeroExtend (startEmbed q a) ψ) - qhtTagOutput q a j ψ‖ ≤ ε) :
    let T := compression C.unitary (startEmbed q a) (finishEmbed q a (natToBits q k))
    (∀ v, ‖T v‖ ≤ ‖v‖) ∧
      ∀ j : ℕ, j < 2^q → (j:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
        ‖T (discreteHermiteKet q j) - (if j = k then discreteHermiteKet q k else 0)‖ ≤ ε := by
  classical
  intro T
  refine ⟨compression_contract _ (circuit_unitary_mem_unitaryGroup C) _ _,?_⟩
  intro j hj hj'
  have H := hC j hj hj'
  dsimp only at H
  rw [← finish_extend] at H
  have E := compression_approx C.unitary (startEmbed q a)
    (finishEmbed q a (natToBits q k)) (finishEmbed q a (natToBits q j)) _ _ ε H
  rw [compressed_tag] at E
  by_cases he : j = k
  · subst j
    simpa [T] using E
  · have Hne : natToBits q k ≠ natToBits q j := mt (bits_index_injective q hk hj).mp (Ne.symm he)
    rw [if_neg Hne] at E
    simpa [T,he] using E
private def backWire (n m : ℕ) : Fin m ↪ Fin (n+m) :=
  ⟨Fin.natAdd n,Fin.natAdd_injective m n⟩

private def labels (q a : ℕ) : Fin q ↪ Fin (q+(q+(q+a))) :=
  Fin.castAddEmb (q+(q+a))

private def clockWire (q a : ℕ) : Fin q ↪ Fin (q+(q+(q+a))) :=
  ((Fin.castAddEmb a).trans (backWire q _)).trans (backWire q _)

private def filterWires (q a : ℕ) : Fin (q+q) ↪ Fin (q+(q+(q+a))) :=
  { toFun := fun j => ⟨q+j.val, by have := j.isLt; omega⟩
    inj' := fun i j h => Fin.ext (by have H := congrArg Fin.val h; dsimp at H; omega) }

private def prepWires (q a : ℕ) : Fin (q+(q+a)) ↪ Fin (q+(q+(q+a))) :=
  { toFun := fun j => ⟨if j.val < q+q then j.val else j.val+q, by
      have := j.isLt; split_ifs <;> omega⟩
    inj' := by
      intro i j h
      have H := congrArg Fin.val h
      change (if i.val < q+q then i.val else i.val+q) =
        (if j.val < q+q then j.val else j.val+q) at H
      apply Fin.ext
      split_ifs at H <;> omega }

private theorem not_label_clock (q a : ℕ) (i j : Fin q) : labels q a i ≠ clockWire q a j := by
  intro h
  have H := congrArg Fin.val h
  change i.val = q+(q+j.val) at H
  have := i.isLt
  omega

private theorem filter_outside_label (q a : ℕ) (i : Fin q) :
    labels q a i ∉ Set.range (filterWires q a) := by
  rintro ⟨j,h⟩
  have H := congrArg Fin.val h
  change q+j.val = i.val at H
  have := i.isLt
  omega

private theorem clock_outside_prep (q a : ℕ) (j : Fin q) :
    clockWire q a j ∉ Set.range (prepWires q a) := by
  rintro ⟨i,h⟩
  have H := congrArg Fin.val h
  change (if i.val < q+q then i.val else i.val+q) = q+(q+j.val) at H
  have := j.isLt
  split_ifs at H <;> omega

private theorem prep_or_clock (q a : ℕ) (i : Fin (q+(q+(q+a)))) :
    i ∈ Set.range (prepWires q a) ∨ i ∈ Set.range (clockWire q a) := by
  have hi := i.isLt
  by_cases h : i.val < q+q
  · left
    refine ⟨⟨i.val,by omega⟩, Fin.ext ?_⟩
    change (if i.val < q+q then i.val else i.val+q) = i.val
    rw [if_pos h]
  · by_cases h' : i.val < q+q+q
    · right
      refine ⟨⟨i.val-(q+q),by omega⟩,Fin.ext ?_⟩
      change q+(q+(i.val-(q+q))) = i.val
      omega
    · left
      refine ⟨⟨i.val-q,by omega⟩, Fin.ext ?_⟩
      change (if i.val-q < q+q then i.val-q else (i.val-q)+q) = i.val
      rw [if_neg (by omega)]
      omega

private def word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) : Qubits (q+(q+(q+a))) :=
  Fin.append r (Fin.append x (Fin.append c w))

private theorem prep_word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) :
    word4 r x c w ∘ prepWires q a = Fin.append r (Fin.append x w) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have H : prepWires q a (j.castAdd (q+a)) = j.castAdd (q+(q+a)) := by
      apply Fin.ext
      change (if j.val < q+q then j.val else j.val+q) = j.val
      rw [if_pos (by have := j.isLt; omega)]
    simp [word4,H,Fin.append_left]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have H : prepWires q a (Fin.natAdd q (l.castAdd a)) =
          Fin.natAdd q (l.castAdd (q+a)) := by
        apply Fin.ext
        change (if q+l.val < q+q then q+l.val else q+l.val+q) = q+l.val
        rw [if_pos (by have := l.isLt; omega)]
      simp [word4,H,Fin.append_left,Fin.append_right]
    · have H : prepWires q a (Fin.natAdd q (Fin.natAdd q l)) =
          Fin.natAdd q (Fin.natAdd q (Fin.natAdd q l)) := by
        apply Fin.ext
        change (if q+(q+l.val) < q+q then q+(q+l.val) else q+(q+l.val)+q) =
          q+(q+(q+l.val))
        rw [if_neg (by omega)]
        omega
      simp [word4,H,Fin.append_right]

private theorem filter_word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) :
    word4 r x c w ∘ filterWires q a = Fin.append x c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have H : filterWires q a (j.castAdd q) = Fin.natAdd q (j.castAdd (q+a)) := Fin.ext rfl
    simp [word4,H,Fin.append_left,Fin.append_right]
  · have H : filterWires q a (Fin.natAdd q j) =
        Fin.natAdd q (Fin.natAdd q (j.castAdd a)) := Fin.ext rfl
    change word4 r x c w (filterWires q a (Fin.natAdd q j)) = Fin.append x c (Fin.natAdd q j)
    rw [H]
    change Fin.append r (Fin.append x (Fin.append c w)) (Fin.natAdd q (Fin.natAdd q (j.castAdd a))) = Fin.append x c (Fin.natAdd q j)
    rw [Fin.append_right,Fin.append_right,Fin.append_left,Fin.append_right]

private theorem clock_word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) (j : Fin q) :
    word4 r x c w (clockWire q a j) = c j := by
  change Fin.append r (Fin.append x (Fin.append c w))
    (Fin.natAdd q (Fin.natAdd q (j.castAdd a))) = _
  simp only [Fin.append_right,Fin.append_left]

private theorem label_word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) (j : Fin q) :
    word4 r x c w (labels q a j) = r j := Fin.append_left _ _ _

private theorem filter_fiber_word4 {q a : ℕ} (r x c : Qubits q) (w : Qubits a) (y d : Qubits q) :
    fillEmb (filterWires q a) (word4 r x c w) (Fin.append y d) = word4 r y d w := by
  funext i
  by_cases hi : i ∈ Set.range (filterWires q a)
  · obtain ⟨j,rfl⟩ := hi
    change fillOn (filterWires q a) (word4 r x c w) (Fin.append y d) _ = _
    rw [fillOn_inside]
    exact (congrFun (filter_word4 r y d w) j).symm
  · change fillOn (filterWires q a) (word4 r x c w) (Fin.append y d) i = _
    rw [fillOn_outside _ _ _ hi]
    revert hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro _
      simp [word4,Fin.append_left]
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro hi
        exact (hi ⟨j'.castAdd q,Fin.ext rfl⟩).elim
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j'
        · intro hi
          exact (hi ⟨Fin.natAdd q l,Fin.ext rfl⟩).elim
        · intro _
          simp [word4,Fin.append_right]

private theorem xor_zero_clock {q a : ℕ} (r x : Qubits q) (w : Qubits a) :
    (fun i => if h : i ∈ Set.range (clockWire q a) then
      Bool.xor (word4 r x (fun _ => false) w i) (word4 r x (fun _ => false) w (labels q a h.choose))
      else word4 r x (fun _ => false) w i) = word4 r x r w := by
  classical
  funext i
  by_cases hi : i ∈ Set.range (clockWire q a)
  · rw [dif_pos hi]
    have H := hi.choose_spec
    simp only [label_word4]
    have H₀ : word4 r x (fun _ => false) w i = false := (congrArg (word4 r x (fun _ => false) w) H).symm.trans (clock_word4 _ _ _ _ _)
    have H₁ : word4 r x r w i = r hi.choose := (congrArg (word4 r x r w) H).symm.trans (clock_word4 _ _ _ _ _)
    rw [H₀,H₁]
    cases r hi.choose <;> rfl
  · rw [dif_neg hi]
    revert hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro _
      simp [word4,Fin.append_left]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · intro _
        simp [word4,Fin.append_left,Fin.append_right]
      · refine Fin.addCases (fun p => ?_) (fun p => ?_) l
        · intro hi
          exact (hi ⟨p,rfl⟩).elim
        · intro _
          simp [word4,Fin.append_right]

private theorem fill_prep_ket {q a : ℕ} (A : Circuit gates12 (q+(q+a)))
    (k : ℕ) (x c : Qubits q) :
    act (Circuit.unitary (A.map (Thm49Primitives.GateApp.mapWires (prepWires q a))))
      (ket (word4 (natToBits q k) (fun _ => false) (fun _ => false) (fun _ : Fin a => false)))
      (word4 (natToBits q k) x c (fun _ : Fin a => false)) =
        if c = (fun _ => false) then qhtGoodSamples A k x else 0 := by
  classical
  rw [act_embed_ket,prep_word4,prep_word4]
  by_cases hc : c = (fun _ => false)
  · subst c
    have H : ∀ i ∉ Set.range (prepWires q a),
        word4 (natToBits q k) x (fun _ => false) (fun _ : Fin a => false) i =
        word4 (natToBits q k) (fun _ => false) (fun _ => false) (fun _ : Fin a => false) i := by
      intro i hi
      obtain ⟨j,rfl⟩ := (prep_or_clock q a i).resolve_left hi
      rw [clock_word4,clock_word4]
    rw [if_pos H,if_pos rfl]
    have hz : Fin.append (fun _ : Fin q => false) (fun _ : Fin a => false) =
        (fun _ : Fin (q+a) => false) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Fin.append_left _ _ _
      · exact Fin.append_right _ _ _
    rw [hz]
    rfl
  · have H : ¬ (∀ i ∉ Set.range (prepWires q a),
        word4 (natToBits q k) x c (fun _ : Fin a => false) i =
        word4 (natToBits q k) (fun _ => false) (fun _ => false) (fun _ : Fin a => false) i) := by
      intro H
      apply hc
      funext j
      have hh := H (clockWire q a j) (clock_outside_prep q a j)
      rwa [clock_word4,clock_word4] at hh
    rw [if_neg H,if_neg hc]

private theorem append_empty (q : ℕ) (x : Qubits q) :
    Fin.append x (fun _ : Fin 0 => false) = x := by
  funext i
  have H := Fin.append_left x (fun _ : Fin 0 => false) i
  exact H

private theorem swap_at (q : ℕ) (S : Circuit gates12 (q+q))
    (hS : ∀ (x y : Qubits q) (w : Qubits 0),
      act S.unitary (ket (Fin.append x (Fin.append y w))) = ket (Fin.append y (Fin.append x w)))
    (v : EuclideanSpace ℂ (Qubits (q+q))) (x y : Qubits q) :
    act S.unitary v (Fin.append x y) = v (Fin.append y x) := by
  classical
  change (∑ z, S.unitary (Fin.append x y) z*v z) = _
  have cs (z : Qubits (q+q)) : S.unitary (Fin.append x y) z =
      if z = Fin.append y x then 1 else 0 := by
    obtain ⟨⟨a,b,w⟩,rfl⟩ := (qreg q 0).surjective z
    have W : w = fun _ => false := funext (fun i => Fin.elim0 i)
    subst w
    have H := congrFun (congrArg (fun z : EuclideanSpace ℂ (Qubits (q+q)) => z.ofLp)
      (hS a b (fun _ : Fin 0 => false))) (Fin.append x y)
    rw [append_empty,append_empty] at H
    change act S.unitary (ket (Fin.append a b)) (Fin.append x y) =
      (ket (Fin.append b a) : EuclideanSpace ℂ (Qubits (q+q))) (Fin.append x y) at H
    rw [ket_coordinate] at H
    change S.unitary (Fin.append x y) (Fin.append a (Fin.append b (fun _ : Fin 0 => false))) = _
    rw [append_empty,H]
    change (ket (Fin.append b a) : EuclideanSpace ℂ _) (Fin.append x y) = (if Fin.append a (Fin.append b (fun _ : Fin 0 => false)) = Fin.append y x then 1 else 0)
    rw [append_empty]
    have EE (a b c d : Qubits q) : Fin.append a b = Fin.append c d ↔ a=c ∧ b=d := by
      constructor
      · intro h
        have E : qreg q 0 (a,b,fun _ => false) = qreg q 0 (c,d,fun _ => false) := by
          change Fin.append a (Fin.append b (fun _ : Fin 0 => false)) =
            Fin.append c (Fin.append d (fun _ : Fin 0 => false))
          simpa only [append_empty] using h
        have F := (qreg q 0).injective E
        exact ⟨congrArg Prod.fst F,congrArg (fun p => p.2.1) F⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [ket,PiLp.single_apply,EE]
    by_cases h₁ : a = y <;> by_cases h₂ : b = x <;> simp [h₁,h₂,eq_comm (a := y),eq_comm (a := x),and_comm]
  simp_rw [cs,ite_mul,one_mul,zero_mul]
  simp

private theorem sliced_prep_state {q a : ℕ} (A : Circuit gates12 (q+(q+a)))
    (k : ℕ) (x : Qubits q) :
    WithLp.toLp 2 (fun z : Qubits (q+q) =>
      act (Circuit.unitary (A.map (Thm49Primitives.GateApp.mapWires (prepWires q a))))
        (ket (word4 (natToBits q k) (fun _ => false) (fun _ => false) (fun _ : Fin a => false)))
        (fillEmb (filterWires q a) (word4 (natToBits q k) x (natToBits q k) (fun _ : Fin a => false)) z)) =
      zeroExtend (startEmbed q 0) (qhtGoodSamples A k) := by
  classical
  ext z
  obtain ⟨⟨y,d,w⟩,rfl⟩ := (qreg q 0).surjective z
  have W : w = fun _ => false := funext (fun i => Fin.elim0 i)
  subst w
  change act _ _ (fillEmb (filterWires q a) _ (Fin.append y (Fin.append d (fun _ : Fin 0 => false)))) =
    zeroExtend (startEmbed q 0) _ (Fin.append y (Fin.append d (fun _ : Fin 0 => false)))
  rw [append_empty,filter_fiber_word4,fill_prep_ket,start_extend]
  change (if d = (fun _ => false) then qhtGoodSamples A k y else 0) =
    (if ∀ j : Fin q, Fin.append y d (Fin.natAdd q j) = false then
      qhtGoodSamples A k (Fin.append y d ∘ Fin.castAddEmb q) else 0)
  have hy : Fin.append y d ∘ Fin.castAddEmb q = y := funext (Fin.append_left _ _)
  rw [hy]
  simp only [Fin.append_right]
  by_cases h : d = fun _ => false
  · subst d
    rw [if_pos rfl,if_pos (fun _ => rfl)]
  · rw [if_neg h,if_neg (fun H => h (funext H))]

private theorem prep_preserves_label {q a : ℕ} (A : Circuit gates12 (q+(q+a)))
    (hA : qhtPreservesTag A) :
    qhtPreservesTag (a := q+a) (A.map (Thm49Primitives.GateApp.mapWires (prepWires q a))) := by
  intro y z h
  rw [map_unitary,embedOp,Matrix.of_apply]
  split_ifs
  · apply hA
    intro he
    apply h
    funext j
    have H := congrFun he j
    have E : prepWires q a (j.castAdd (q+a)) = labels q a j := by
      apply Fin.ext
      change (if j.val < q+q then j.val else j.val+q) = j.val
      rw [if_pos (by have := j.isLt; omega)]
    change y (prepWires q a (j.castAdd (q+a))) = z (prepWires q a (j.castAdd (q+a))) at H
    change y (labels q a j) = z (labels q a j)
    rwa [E] at H
  · rfl

private theorem tag_append {q a : ℕ} {A B : Circuit gates12 (q+(q+a))}
    (hA : qhtPreservesTag A) (hB : qhtPreservesTag B) : qhtPreservesTag (A++B) := by
  intro y z h
  rw [circuit_unitary_append,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases H : y ∘ Fin.castAddEmb (q+a) = x ∘ Fin.castAddEmb (q+a)
  · rw [hA x z (fun H' => h (H.trans H')),mul_zero]
  · rw [hB y x H,zero_mul]

theorem solution :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q a : ℕ, 0 < q → ∀ A : Circuit gates12 (q+(q+a)), qhtPreservesTag A →
      ∃ P : Circuit gates12 (q+(q+(q+a))), P.size ≤ A.size+82*q^3 ∧ qhtPreservesTag P ∧
        ∀ k : ℕ, k < 2^q →
          ∃ T : EuclideanSpace ℂ (Qubits q) →L[ℂ] EuclideanSpace ℂ (Qubits q),
          (∀ v, ‖T v‖ ≤ ‖v‖) ∧ qhtGoodSamples P k = T (qhtGoodSamples A k) ∧
          ∀ j : ℕ, j < 2^q → (j:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
            ‖T (discreteHermiteKet q j) - (if j = k then discreteHermiteKet q k else 0)‖ ≤
              (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q) := by
  classical
  obtain ⟨B,c,hB,hc,hphase⟩ := qht_phase_filter_circuit
  refine ⟨B,c,hB,hc,?_⟩
  intro q a hq A hA
  obtain ⟨C,hCsize,hC⟩ := hphase q 0 hq
  obtain ⟨S,hSsize,hS⟩ := qht_sample_clock_swap q 0
  obtain ⟨X,hXsize,hX⟩ := oscillator_label_xor (labels q a) (clockWire q a) (not_label_clock q a)
  let A' : Circuit gates12 (q+(q+(q+a))) := A.map (Thm49Primitives.GateApp.mapWires (prepWires q a))
  let C' : Circuit gates12 (q+(q+(q+a))) := (C++S).map (Thm49Primitives.GateApp.mapWires (filterWires q a))
  let P : Circuit gates12 (q+(q+(q+a))) := (A'++C')++X
  have hCtag : qhtPreservesTag C' := by
    exact embed_preserves_outside (filterWires q a) (labels q a) (filter_outside_label q a) (C++S)
  have hXtag : qhtPreservesTag X := by
    intro y z h
    rw [← ket_coordinate]
    obtain ⟨H,Ht⟩ := hX (ket z) y
    rw [H]
    let y' : Qubits (q+(q+(q+a))) := fun i =>
      if h : i ∈ Set.range (clockWire q a) then Bool.xor (y i) (y (labels q a h.choose)) else y i
    have he : y' ≠ z := by
      intro he
      apply h
      funext j
      exact (Ht j).symm.trans (congrFun he (labels q a j))
    change (ket z : EuclideanSpace ℂ _) y' = 0
    simp [ket,Pi.single_apply,he]
  refine ⟨P,?_,tag_append (tag_append (prep_preserves_label A hA) hCtag) hXtag,?_⟩
  · have hs : P.size = A.size+C.size+S.size+X.size := by
      simp only [P,A',C',Circuit.size,List.length_append,List.length_map,Nat.add_assoc]
    rw [hs,hXsize]
    have hm : q ≤ q^3 := by
      have h := show 1 ≤ q by omega
      nlinarith [Nat.mul_le_mul_right q h,Nat.mul_le_mul_right (q^2) h]
    omega
  · intro k hk
    let T := compression C.unitary (startEmbed q 0) (finishEmbed q 0 (natToBits q k))
    have HB (j : ℕ) (hj : j < 2^q) (hj' : (j:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ)) :
        ‖act C.unitary (zeroExtend (startEmbed q 0) (discreteHermiteKet q j)) -
            qhtTagOutput q 0 j (discreteHermiteKet q j)‖ ≤ (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q) := by
      rw [start_extend]
      exact hC j hj hj'
    obtain ⟨hT,hTu⟩ := oscillator_select_degree q 0 k hk C _ HB
    refine ⟨T,hT,?_,hTu⟩
    ext x
    let r := natToBits q k
    let z : Qubits (q+(q+(q+a))) := word4 r (fun _ => false) (fun _ => false) (fun _ => false)
    let y : Qubits (q+(q+(q+a))) := word4 r x (fun _ => false) (fun _ => false)
    have hz : Fin.append r (fun _ : Fin (q+(q+a)) => false) = z := by
      unfold z word4
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact (Fin.append_left (fun _ : Fin q => false) _ j).symm
      · rw [Fin.append_right]
        refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
        · exact (Fin.append_left (fun _ : Fin q => false) (fun _ : Fin a => false) j').symm
        · exact (Fin.append_right (fun _ : Fin q => false) (fun _ : Fin a => false) j').symm
    have hy : Fin.append r (Fin.append x (fun _ : Fin (q+a) => false)) = y := by
      unfold y word4
      congr 2
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact (Fin.append_left (fun _ : Fin q => false) (fun _ : Fin a => false) j).symm
      · exact (Fin.append_right (fun _ : Fin q => false) (fun _ : Fin a => false) j).symm
    change act P.unitary (ket (Fin.append r (fun _ : Fin (q+(q+a)) => false)))
      (Fin.append r (Fin.append x (fun _ : Fin (q+a) => false))) = _
    rw [hz,hy]
    unfold P
    rw [circuit_unitary_append,act_mul,(hX _ _).1]
    change act (Circuit.unitary (A'++C')) (ket z)
      (fun i => if h : i ∈ Set.range (clockWire q a) then Bool.xor (y i) (y (labels q a h.choose)) else y i) = _
    rw [show (fun i => if h : i ∈ Set.range (clockWire q a) then Bool.xor (y i) (y (labels q a h.choose)) else y i) =
      word4 r x r (fun _ : Fin a => false) from xor_zero_clock r x _]
    rw [circuit_unitary_append,act_mul,show C'.unitary = embedOp (Circuit.unitary (C++S)) (filterWires q a) from map_unitary _ _,
      embed_fiber,filter_word4]
    change act (Circuit.unitary (C++S)) _ (Fin.append x r) = _
    rw [circuit_unitary_append,act_mul,swap_at q S hS]
    have H : (WithLp.toLp 2 fun x' =>
      act A'.unitary (ket z) (fillEmb (filterWires q a) (word4 r x r (fun _ : Fin a => false)) x')) =
        zeroExtend (startEmbed q 0) (qhtGoodSamples A k) := sliced_prep_state A k x
    refine (congrArg (fun u : EuclideanSpace ℂ (Qubits (q+q)) =>
      act C.unitary u (Fin.append r x)) H).trans ?_
    change _ = slice (finishEmbed q 0 r) (act C.unitary (zeroExtend (startEmbed q 0) (qhtGoodSamples A k))) x
    rw [slice_apply]
    change _ = act C.unitary _ (Fin.append r (Fin.append x (fun _ : Fin 0 => false)))
    rw [append_empty]
