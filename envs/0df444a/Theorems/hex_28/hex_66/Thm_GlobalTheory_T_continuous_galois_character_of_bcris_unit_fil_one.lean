-- Prove2me | Theorems.hex_28.hex_66.Thm_GlobalTheory_T_continuous_galois_character_of_bcris_unit_fil_one
-- name    : GlobalTheory.T.continuous_galois_character_of_bcris_unit_fil_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:38.224478+00:00
-- url     : https://prove2.me/theorems/28662cd3-b9dd-5c78-bb72-0d6a829c83b8
-- title:
--   T: continuous galois character of bcris unit fil one
-- statement:
--   The T construction uses the continuous galois character of bcris unit fil one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisCharacterOfBcrisUnitFilOneStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisCharacterOfBcrisUnitFilOneStatement.lean#L11-L12

import Mathlib
import Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOne
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOneStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_galois_character_of_bcris_unit_fil_one : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (x : P.R.B), IsUnit x → P.ιB x ∈ (P.PD K).Fil 1 → P.ιB x ∉ (P.PD K).Fil 2 → ∀ c : ↥(GK K) →* (↥(K0 K))ˣ, (∀ g : ↥(GK K), P.actQ (g : GQ l) x = algebraMap ↥(K0 K) P.R.B ((c g : (↥(K0 K))ˣ) : ↥(K0 K)) * x) → Continuous (fun g : ↥(GK K) => (((c g : (↥(K0 K))ˣ) : ↥(K0 K)) : Om l)) := by sorry
