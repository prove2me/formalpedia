-- Prove2me | Theorems.hex_46.hex_aa.Thm_Formalism_MainNotions_BesselDiscreteSeries_dsigCW_word
-- name    : Formalism.MainNotions.BesselDiscreteSeries.dsigCW_word
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:51.298833+00:00
-- url     : https://prove2.me/theorems/46aae28b-6a39-5110-95af-32ce8cfa740e
-- title:
--   Bessel Discrete Series: dsig CW word
-- statement:
--   The Bessel Discrete Series construction uses the dsig CW word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L47-L57

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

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

theorem Formalism.MainNotions.BesselDiscreteSeries.dsigCW_word (hσ : IsURepOn (UJset ε) σ) (w : List (Fin n × Fin n)) (x : smD ε σ) :
    Formalism.L2.SG.LitS.dsigCW ε σ (w.map Formalism.L2.SG.LitS.unitM) x =
      (((w.map fun p => smE ε σ p.1 p.2).prod x : smD ε σ) : H) := by sorry
