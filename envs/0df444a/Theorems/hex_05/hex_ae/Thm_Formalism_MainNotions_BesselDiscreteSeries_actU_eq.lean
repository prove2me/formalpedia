-- Prove2me | Theorems.hex_05.hex_ae.Thm_Formalism_MainNotions_BesselDiscreteSeries_actU_eq
-- name    : Formalism.MainNotions.BesselDiscreteSeries.actU_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:40.705081+00:00
-- url     : https://prove2.me/theorems/05aec4d5-d047-59e0-9b6e-b741e0d74b6e
-- title:
--   Bessel Discrete Series: act U eq
-- statement:
--   The Bessel Discrete Series construction uses the act U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L63-L69

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem Formalism.MainNotions.BesselDiscreteSeries.actU_eq (hσ : IsURepOn (UJset ε) σ) (p : FreeAlgebra ℂ (Fin n × Fin n)) (x : smD ε σ) :
    Formalism.L2.SG.LitS.actU ε σ p x = ((smAlg ε σ p x : smD ε σ) : H) := by sorry
