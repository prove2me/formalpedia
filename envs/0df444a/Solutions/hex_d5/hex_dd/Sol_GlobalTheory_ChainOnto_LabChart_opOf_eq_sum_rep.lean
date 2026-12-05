-- Prove2me | solution 1 for GlobalTheory.ChainOnto.LabChart.opOf_eq_sum_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:38.740974+00:00
-- url     : https://prove2.me/submissions/12c15173-cacb-458e-a856-598c709bcb3c

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_9c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeOfUnitarisableHasSatake
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeOperatorMoveAcrossInvariantBilinear
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm
import Definitions.hex_af.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPrimeLabelOperatorsEqChartHeckeOperators
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4e.hex_4e.Thm_GlobalTheory_AdelicU_Supp_emb_mem_KsphC
import Theorems.hex_69.hex_e9.Thm_GlobalTheory_AdelicU_Supp_suppF_iff_of_isPrimeIdem
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_AdelicU_emb_injective
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_5e.hex_33.Thm_GlobalTheory_LFun_comp_finAdEquiv
import Theorems.hex_34.hex_8a.Thm_GlobalTheory_LFun_divAt_of_diagonal
import Theorems.hex_08.hex_b4.Thm_GlobalTheory_LFun_rep_image
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_17.Thm_GlobalTheory_SphLabelOps_label_operators
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (opOf hyp)
noncomputable section
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.LabChart
variable {D : D7}
namespace GlobalTheory.ChainOnto.LabChart
theorem _root_.solution {V : HSp D} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (h : w.under (𝓞 D.host.F) = v) {a : GL (Fin V.rank) (w.adicCompletion D.host.E)} (ha : IsFrameAt w (frameLat V) a)
    {g : Gv V v} {d : Fin V.rank → ℤ} (hd : Antitone d) {u : Fin V.rank → w.adicCompletion D.host.E}
    (hu : ∀ i, Valued.v (u i) = WithZero.exp (-d i))
    (hg : (a⁻¹ * locMat D.sp.cm.sig V.gram h g * a).1 = Matrix.diagonal u)
    {R0 : Finset (Gv V v)} (r1 : ∀ γ ∈ R0, ∃ k₁ ∈ Kv V v, ∃ k₂ ∈ Kv V v, γ = k₁ * g * k₂)
    (r2 : ∀ x, (∃ k₁ ∈ Kv V v, ∃ k₂ ∈ Kv V v, x = k₁ * g * k₂) → ∃! γ, γ ∈ R0 ∧ γ⁻¹ * x ∈ Kv V v)
    {M : Type} [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M) (x : M)
    (hx : ∀ k ∈ Kv V v, π (embV V v k) x = x) :
    opOf π w (Finsupp.single (List.ofFn d) 1) x = ∑ γ ∈ R0, π (embV V v γ) x := by
  classical
  obtain ⟨e, f, hef⟩ := GlobalTheory.IdemSupport.exists_isPrimeIdem (comp_finAdEquiv D) w
  obtain ⟨ϖ, p1, p2⟩ : ∃ ϖ ∈ w.asIdeal, ϖ ∉ w.asIdeal ^ 2 :=
    SetLike.exists_of_lt (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 le_rfl)
  have hs := Supp.suppF_iff_of_isPrimeIdem V hef h
  have hK : ∀ y, y ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k} ↔ ∃ k ∈ Kv V v, embV V v k = y := fun y => by
    constructor
    · rintro ⟨m1, m2⟩
      obtain ⟨k, rfl⟩ := (hs y).1 m2
      exact ⟨k, (Supp.emb_mem_KsphC V k).1 m1, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Supp.emb_mem_KsphC V k).2 hk, (hs _).2 ⟨k, rfl⟩⟩
  obtain ⟨s1, s2⟩ := rep_image (embV V v) (emb_injective _ _ v) hK r1 r2
  have hR : GlobalTheory.Hk3.SphOp V w (List.ofFn d) (R0.image (embV V v)) := by
    refine ⟨e, f, ϖ, embV V v g, ?_, hef, p1, p2, List.pairwise_ofFn.2 fun i j hij => hd hij.le, fun _ _ => Iff.rfl,
      fun _ _ _ => rfl, (hs _).2 ⟨g, rfl⟩, divAt_of_diagonal h hef p1 p2 ha hu (by rw [proj_emb_self, hg]),
      fun γ hγ => ?_, fun γ hγ => ⟨?_, s1 γ hγ⟩, s2⟩
    · intro u hu; exact absurd hu (Finset.notMem_empty u)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hγ
      exact (hs _).2 ⟨y, rfl⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hγ
      exact mem_finPts.2 (projInf_emb _ _ v y)
  have hhyp : ∀ k ∈ hyp V w, π k x = x := by
    rintro k ⟨hk, e', f', hef', hsf⟩
    obtain ⟨y, rfl⟩ := (Supp.suppF_iff_of_isPrimeIdem V hef' h k).1 hsf
    exact hx y ((Supp.emb_mem_KsphC V y).1 hk)
  rw [← ((GlobalTheory.SphLabelOps.label_operators V w).1 _ _ hR).2 M π x hhyp, Finset.sum_image (emb_injective _ _ v).injOn]
end GlobalTheory.ChainOnto.LabChart
