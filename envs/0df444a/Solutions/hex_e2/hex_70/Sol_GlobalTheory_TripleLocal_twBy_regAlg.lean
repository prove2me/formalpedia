-- Prove2me | solution 1 for GlobalTheory.TripleLocal.twBy_regAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:04:30.588908+00:00
-- url     : https://prove2.me/submissions/62a00799-a09e-4e80-bce6-b976eee87b27

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_d5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AttOfFrobMatch
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHypothesesOfAttached
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Definitions.hex_cd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCSDOfIsEtaT
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhereStatement
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Theorems.hex_0a.hex_ff.Thm_GlobalTheory_TripleLocal_twBy_inf
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_true_apply
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_JumpDictionaryFoundation_exists_embOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleLocal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open Formalism.L2.Host Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.RowTie (WDTie)
open GlobalTheory.HeightCounting (CharSide)
open GlobalTheory.GalOfCusp GlobalTheory.TripleGal GlobalTheory.Triple
open GlobalTheory.TypeLeaf (FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
open GlobalTheory.JumpDictionaryFoundation (exists_embOver embOver_true_apply)
variable {D : D7} {C₀ : CharFrame D} (S : CharSide D C₀) {n : ℕ} (π : D.naut.CG n) {ξ : HChar D.host.E} (hξ : ξ.IsUnitary)
variable {π}
namespace GlobalTheory.TripleLocal
theorem _root_.solution (hr : D.naut.ralg π) {a : D.R.Psi → ℚ} (h : ξ.HasInfQ (embPsi D.host) a) {s : ℝ}
    (hs : ∀ g, (∃ m : ℤ, (a g : ℂ) + s = m) ∧ ∃ m : ℤ, -(a g : ℂ) + s = m) : RegAlgShift D.naut (twBy S π hξ) s := by
  intro φ
  obtain ⟨h1, h2⟩ := (D.naut.ralg_def π).1 hr φ
  obtain ⟨c, m, hc, hm⟩ : ∃ (c : ℂ) (m : ℤ),
      D.naut.infG (twBy S π hξ) φ = (D.naut.infG π φ).map (· + c) ∧ c + s = m := by
    obtain ⟨τ, b, rfl⟩ := exists_embOver D φ
    obtain ⟨⟨m, hm⟩, m', hm'⟩ := hs (D.eTau τ)
    cases b
    exacts [⟨_, m, (twBy_inf S hξ h τ).1, hm⟩, ⟨_, m', (twBy_inf S hξ h τ).2, hm'⟩]
  rw [hc]
  refine ⟨h1.map (add_left_injective c), fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨k, rfl⟩ := h2 y hy
  exact ⟨k + m, by push_cast; rw [← hm]; ring⟩
end GlobalTheory.TripleLocal
