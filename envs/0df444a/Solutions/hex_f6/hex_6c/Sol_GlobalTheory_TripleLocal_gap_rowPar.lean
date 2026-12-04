-- Prove2me | solution 1 for GlobalTheory.TripleLocal.gap_rowPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:52.326751+00:00
-- url     : https://prove2.me/submissions/e581c73c-5263-4a4e-924b-f02df8b1af87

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
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_TripleLocal_b_mono
import Theorems.hex_dc.hex_50.Thm_GlobalTheory_TripleLocal_u_last_le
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
namespace GlobalTheory.TripleLocal
theorem _root_.solution {R : Ranks} (P : HCParam R) (j : Fin R.m) {y : ℚ} (hy : y ∈ rowPar P) :
    ((R.t : ℚ) + 3) / 2 ≤ y + P.e j ∨ y + P.e j ≤ -(((R.t : ℚ) + 3) / 2) := by
  have hk := R.m_add_three_le_k
  have h0 := P.gap_be j
  rcases Multiset.mem_add.1 hy with h | h
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
    have h1 := P.v_gt_u a
    have h2 := u_last_le P (by omega) ⟨a.1 + 1, by omega⟩
    have h3 := P.u_last_gt (by omega) j.pos
    have h4 := b_mono P (show (⟨0, j.pos⟩ : Fin R.m) ≤ j from Nat.zero_le _)
    left
    linarith
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
    rcases le_or_gt a j with h1 | h1
    · have := b_mono P h1
      left
      linarith
    · have h2 := P.gap_eb j (by have : j.1 < a.1 := h1; omega)
      have h3 := b_mono P (show (⟨j.1 + 1, by have : j.1 < a.1 := h1; omega⟩ : Fin R.m) ≤ a from h1)
      right
      linarith
end GlobalTheory.TripleLocal
