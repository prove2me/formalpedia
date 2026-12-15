-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.proposition_3_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:51:13.469077+00:00
-- url     : https://prove2.me/submissions/8f54264c-0d01-4b48-bb9b-9fe7a45674de

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem p37_triv_of_equiv {K M Q : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace M] [TopologicalSpace Q] (R : PrincipalBundle K M Q) (f : C(Q, K))
    (hf : ∀ q k, f (R.right.act q k) = f q * k) : IsTrivialPrincipal R := by
  have h := R.local_trivial
  choose U hU hmU e he1 he2 using h
  -- fibre transitivity
  have trans : ∀ q q' : Q, R.proj q = R.proj q' → ∃ a, q' = R.right.act q a := by
    intro q q' hq
    have hp : R.proj q ∈ U (R.proj q) := hmU _
    have hp' : R.proj q' ∈ U (R.proj q) := hq ▸ hp
    refine ⟨((e (R.proj q) ⟨q, hp⟩).2)⁻¹ * (e (R.proj q) ⟨q', hp'⟩).2, ?_⟩
    have hpa : R.proj (R.right.act q (((e (R.proj q) ⟨q, hp⟩).2)⁻¹ * (e (R.proj q) ⟨q', hp'⟩).2))
        ∈ U (R.proj q) := by rw [R.proj_act]; exact hp
    have h1 := he2 (R.proj q) ⟨q, hp⟩ _ hpa
    have h2 : e (R.proj q) ⟨R.right.act q (((e (R.proj q) ⟨q, hp⟩).2)⁻¹ * (e (R.proj q) ⟨q', hp'⟩).2), hpa⟩
        = e (R.proj q) ⟨q', hp'⟩ := by
      rw [h1]
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((e (R.proj q) ⟨q, hp⟩).1 : M) = ((e (R.proj q) ⟨q', hp'⟩).1 : M)
        rw [he1, he1]; exact hq
      · simp
    have := (e (R.proj q)).injective h2
    exact (congrArg Subtype.val this).symm
  let φ : Q → M × K := fun q => (R.proj q, f q)
  have hinj : Function.Injective φ := by
    intro q q' hqq
    have h1 : R.proj q = R.proj q' := (Prod.ext_iff.mp hqq).1
    have h2 : f q = f q' := (Prod.ext_iff.mp hqq).2
    obtain ⟨a, ha⟩ := trans q q' h1
    rw [ha, hf] at h2
    have : a = 1 := by
      have := mul_left_cancel (a := f q) (b := a) (c := 1) (by rw [mul_one]; exact h2.symm)
      exact this
    rw [ha, this, R.right.act_one]
  let s : ∀ m : M, C(U m, Q) := fun m =>
    ⟨fun x => ((e m).symm (x, 1)).val, by fun_prop⟩
  have hsp : ∀ (m : M) (x : U m), R.proj (s m x) = x.val := by
    intro m x
    have := he1 m ((e m).symm (x, 1))
    rw [(e m).apply_symm_apply] at this
    exact this.symm
  have hsurj : Function.Surjective φ := by
    rintro ⟨m, k⟩
    refine ⟨R.right.act (s m ⟨m, hmU m⟩) ((f (s m ⟨m, hmU m⟩))⁻¹ * k), ?_⟩
    refine Prod.ext ?_ ?_
    · show R.proj _ = m
      rw [R.proj_act, hsp]
    · show f _ = k
      rw [hf]; simp
  let E := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have hcont : Continuous φ := R.proj.continuous.prodMk f.continuous
  have hsymm : Continuous E.symm := by
    rw [continuous_iff_continuousAt]
    rintro ⟨m0, k0⟩
    have hN : IsOpen ((U m0) ×ˢ (Set.univ : Set K)) := (hU m0).prod isOpen_univ
    have hx : (m0, k0) ∈ (U m0) ×ˢ (Set.univ : Set K) := ⟨hmU m0, Set.mem_univ _⟩
    apply ContinuousOn.continuousAt _ (hN.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    let Gf : ((U m0) ×ˢ (Set.univ : Set K) : Set (M × K)) → Q := fun z =>
      R.right.act (s m0 ⟨z.1.1, z.2.1⟩) ((f (s m0 ⟨z.1.1, z.2.1⟩))⁻¹ * z.1.2)
    have hG : Continuous Gf := by
      have c1 : Continuous (fun z : ((U m0) ×ˢ (Set.univ : Set K) : Set (M × K)) =>
          (⟨z.1.1, z.2.1⟩ : U m0)) :=
        Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val)) _
      have c2 : Continuous (fun z : ((U m0) ×ˢ (Set.univ : Set K) : Set (M × K)) =>
          s m0 ⟨z.1.1, z.2.1⟩) := (s m0).continuous.comp c1
      have c3 : Continuous (fun z : ((U m0) ×ˢ (Set.univ : Set K) : Set (M × K)) =>
          (f (s m0 ⟨z.1.1, z.2.1⟩))⁻¹ * z.1.2) :=
        (f.continuous.comp c2).inv.mul (continuous_snd.comp continuous_subtype_val)
      exact R.right.continuous_act.comp (c2.prodMk c3)
    have : (Set.domRestrict ((U m0) ×ˢ (Set.univ : Set K)) E.symm) = Gf := by
      funext z
      show E.symm z.1 = Gf z
      rw [Equiv.symm_apply_eq]
      refine Prod.ext ?_ ?_
      · show z.1.1 = R.proj _
        show _ = R.proj (R.right.act _ _)
        rw [R.proj_act, hsp]
      · show z.1.2 = f _
        rw [hf]; simp
    rw [this]; exact hG
  let eh : Q ≃ₜ M × K := ⟨E, hcont, hsymm⟩
  refine ⟨eh, fun p => rfl, fun p k => ?_⟩
  refine Prod.ext ?_ ?_
  · show R.proj _ = R.proj p
    rw [R.proj_act]
  · show f _ = f p * k
    rw [hf]

theorem solution {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    (R : PrincipalBundle C.t.ker M Q) :
    IsTrivialPrincipal R ↔ IsTrivialIota C R := by
  constructor
  · rintro ⟨e, he1, he2⟩
    let F : Q × G → M × G := fun z => ((e z.1).1, ((e z.1).2 : G) * z.2)
    have hF : ∀ a b : Q × G, (∃ k : C.t.ker, b.1 = R.right.act a.1 k ∧ b.2 = k.val⁻¹ * a.2) →
        F a = F b := by
      rintro a b ⟨k, hk1, hk2⟩
      simp only [F]
      rw [hk1, hk2, he2]
      simp [mul_assoc]
    let L : IotaSpace C R → M × G := Quot.lift F hF
    have hL : Continuous L := by
      apply continuous_quot_lift
      exact (e.continuous.comp continuous_fst).fst.prodMk
        ((continuous_subtype_val.comp (e.continuous.comp continuous_fst).snd).mul continuous_snd)
    let Rinv : M × G → IotaSpace C R := fun x => iotaClass C R (e.symm (x.1, 1)) x.2
    have hRinv : Continuous Rinv := by
      apply continuous_quot_mk.comp
      exact (e.symm.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
    have hli : ∀ x, Rinv (L x) = x := by
      intro x
      induction x using Quot.ind with
      | mk z =>
        obtain ⟨q, g⟩ := z
        show iotaClass C R (e.symm ((e q).1, 1)) (((e q).2 : G) * g) = iotaClass C R q g
        apply Quot.sound
        refine ⟨(e q).2, ?_, ?_⟩
        · have := he2 (e.symm ((e q).1, 1)) (e q).2
          rw [e.apply_symm_apply] at this
          have h3 : e (R.right.act (e.symm ((e q).1, 1)) (e q).2) = e q := by
            rw [this]; simp
          exact (e.injective h3).symm
        · simp
    have hri : ∀ x, L (Rinv x) = x := by
      intro x
      show ((e (e.symm (x.1, 1))).1, ((e (e.symm (x.1, 1))).2 : G) * x.2) = x
      rw [e.apply_symm_apply]
      simp
    refine ⟨⟨⟨L, Rinv, hli, hri⟩, hL, hRinv⟩, ?_, ?_, ?_⟩
    · intro q g
      exact he1 q
    · intro q g k
      show F (q, g * k) = ((F (q, g)).1, (F (q, g)).2 * k)
      simp [F, mul_assoc]
    · intro q g
      show C.t (((e q).2 : G) * g) = C.t g
      rw [map_mul]
      have : C.t ((e q).2 : G) = 1 := (e q).2.property
      rw [this, one_mul]
  · rintro ⟨e, h1, h2, h3⟩
    let f : C(Q, C.t.ker) :=
      ⟨fun q => ⟨(e (iotaClass C R q 1)).2, by
          rw [MonoidHom.mem_ker, h3, map_one]⟩, by
        apply Continuous.subtype_mk
        exact (e.continuous.comp (continuous_quot_mk.comp
          (continuous_id.prodMk continuous_const))).snd⟩
    apply p37_triv_of_equiv R f
    intro q k
    have hcls : iotaClass C R (R.right.act q k) 1 = iotaClass C R q k.val := by
      exact (Quot.sound ⟨k, rfl, by simp⟩ : iotaClass C R q k.val = iotaClass C R (R.right.act q k) 1).symm
    apply Subtype.ext
    show (e (iotaClass C R (R.right.act q k) 1)).2 = (e (iotaClass C R q 1)).2 * k.val
    rw [hcls]
    have := h2 q 1 k.val
    rw [one_mul] at this
    rw [this]
