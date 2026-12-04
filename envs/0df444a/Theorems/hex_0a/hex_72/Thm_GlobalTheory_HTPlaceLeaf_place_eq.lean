-- Prove2me | Theorems.hex_0a.hex_72.Thm_GlobalTheory_HTPlaceLeaf_place_eq
-- name    : GlobalTheory.HTPlaceLeaf.place_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:13:28.196622+00:00
-- url     : https://prove2.me/theorems/0a729ae5-db87-5287-b740-b84ef6714b6a
-- title:
--   HTPlace Leaf: place eq
-- statement:
--   The HTPlace Leaf construction uses the place eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHeightBasePairEqModuleProduct.lean#L163-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHeightBasePairEqModuleProduct.lean#L163-L229

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightScaling
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelModulusPropertiesOnUnits
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.HTPlaceLeaf.place_eq (D : D7) (Z : LocDat D) (p : PlF D) (P : Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS)
    {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (w : Point D.host.E (D.R.rS + 1)) (hZ : ZhatOM (ZhatL F F') = ptMat w)
    (hA : P.A.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame F a))
    (hB : P.B.f = fun b => frFac Z.δ p b • baseChange₂ D p (frame F' b)) (n n' : ℕ)
    (hAT : P.A.T = (n : (D.s.atP p).Fp)) (hBT : P.B.T = (n' : (D.s.atP p).Fp)) :
    (∀ l, l ≤ D.R.rS + 1 → P.Dm l = algebraMap _ _ ((Formalism.L2.SG.Pf.AtPt.yP Z p)⁻¹ ^ (l * (2 * D.R.rS + 1 - l))) *
      (D.s.atP p).ιE (sgnL D.host.E D.R.rS l * leadingPrincipalMinor (ptMat w) l)) ∧
    P.Gv = algebraMap _ _ ((Formalism.L2.SG.Pf.AtPt.yP Z p)⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1))) *
      (D.s.atP p).ιE (GPt (n * n') (toPts w)) := by sorry
