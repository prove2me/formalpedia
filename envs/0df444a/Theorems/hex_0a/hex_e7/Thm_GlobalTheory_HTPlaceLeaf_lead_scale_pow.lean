-- Prove2me | Theorems.hex_0a.hex_e7.Thm_GlobalTheory_HTPlaceLeaf_lead_scale_pow
-- name    : GlobalTheory.HTPlaceLeaf.lead_scale_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:13:01.337105+00:00
-- url     : https://prove2.me/theorems/0ae7529a-1d8d-50f8-96fb-6dd1683061cf
-- title:
--   HTPlace Leaf: lead scale pow
-- statement:
--   The HTPlace Leaf construction uses the lead scale pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHeightBasePairEqModuleProduct.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHeightBasePairEqModuleProduct.lean#L30-L61

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightScaling
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelModulusPropertiesOnUnits
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.RowsConc Formalism.HermitianLatticeCounting.ExpansionTerms ValuativeRel
open GlobalTheory GlobalTheory.HTPlaceLeaf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HTPlaceLeaf.lead_scale_pow {R : Type*} [CommRing R] (r : ℕ) (x : R) (s : Fin (r + 1) → R)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (q : ℕ) (hq : q ≤ r + 1) :
    leadingPrincipalMinor (Matrix.of fun a b : Fin (r + 1) => x ^ (r - a.val) * (s b * M a b) * x ^ (r - b.val)) q =
      x ^ (q * (2 * r + 1 - q)) *
        ((∏ b ∈ Finset.univ.filter (fun b : Fin (r + 1) => b.val < q), s b) * leadingPrincipalMinor M q) := by sorry
