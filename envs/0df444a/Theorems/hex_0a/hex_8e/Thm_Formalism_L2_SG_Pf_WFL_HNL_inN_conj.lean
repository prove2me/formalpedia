-- Prove2me | Theorems.hex_0a.hex_8e.Thm_Formalism_L2_SG_Pf_WFL_HNL_inN_conj
-- name    : Formalism.L2.SG.Pf.WFL.HNL.inN_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:09:38.765277+00:00
-- url     : https://prove2.me/theorems/0a8e9c71-6d85-57bf-bf65-7d3cdbb8634b
-- title:
--   HNL: in N conj
-- statement:
--   The HNL construction uses the in N conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L105-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L105-L122

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}

theorem Formalism.L2.SG.Pf.WFL.HNL.inN_conj {H Hi M : Matrix (Fin n) (Fin n) ℂ} (hH : Formalism.REAL.inUJ ε H) (h1 : H * Hi = 1)
    (h2 : Hi * H = 1) (hge : ∀ a, H *ᵥ e a = e a) (hgz : H *ᵥ z = z) (hM : InN ε e z M) :
    InN ε e z (H * M * Hi) := by sorry
