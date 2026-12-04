-- Prove2me | Theorems.hex_30.hex_47.Thm_Formalism_MainNotions_BigCellDensity_act_eq
-- name    : Formalism.MainNotions.BigCellDensity.act_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:54.778501+00:00
-- url     : https://prove2.me/theorems/30473a4b-aa16-54bb-ac28-c0f6b41fad45
-- title:
--   Big Cell Density: act eq
-- statement:
--   The Big Cell Density construction uses the act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L1553-L1560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L1553-L1560

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel

theorem Formalism.MainNotions.BigCellDensity.act_eq {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (μsec : GramWordSpace.Sec k0)
    (D : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq) (hz : D.z = L.z) (hz' : D.z' = L.z') (hπ : D.π = L.π)
    (hπ' : D.π' = L.π') (p : Formalism.FourierDecayAlt.B.SS (k0 + 1) r) (J : GramWordSpace.GFn L) (g : Mat k0 r) :
    (GramWordSpace.levOf L μsec).act (Matrix.of p.1.1) (Matrix.of p.1.2) (Matrix.of p.2.1) (Matrix.of p.2.2) J g =
      Formalism.FourierDecayAlt.B.xiTau D (1, 1) p • Formalism.FourierDecayAlt.B.rho D p J g := by sorry
