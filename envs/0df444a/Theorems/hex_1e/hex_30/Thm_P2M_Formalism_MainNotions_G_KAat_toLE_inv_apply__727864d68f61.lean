-- Prove2me | Theorems.hex_1e.hex_30.Thm_P2M_Formalism_MainNotions_G_KAat_toLE_inv_apply__727864d68f61
-- name    : P2M_Formalism_MainNotions_G_KAat_toLE_inv_apply__727864d68f61
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:32.842732+00:00
-- url     : https://prove2.me/theorems/1e30d274-068a-5815-baf9-e28ad12f020a
-- title:
--   P2 M Formalism Main Notions G KAat to LE inv apply  727864d68f61: P2 M Formalism Main Notions G KAat to LE inv apply  727864d68f61
-- statement:
--   The P2 M Formalism Main Notions G KAat to LE inv apply  727864d68f61 construction uses the P2 M Formalism Main Notions G KAat to LE inv apply  727864d68f61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L22-L23

import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}

theorem P2M_Formalism_MainNotions_G_KAat_toLE_inv_apply__727864d68f61 (γ : GL (Fin N) E) (x : Fin N → E) : toLE γ⁻¹ (toLE γ x) = x := by sorry

alias «Formalism».«MainNotions».«G».«KAat».«toLE_inv_apply'» := P2M_Formalism_MainNotions_G_KAat_toLE_inv_apply__727864d68f61
