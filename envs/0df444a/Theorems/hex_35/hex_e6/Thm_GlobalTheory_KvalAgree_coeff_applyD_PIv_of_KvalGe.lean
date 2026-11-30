-- Prove2me | Theorems.hex_35.hex_e6.Thm_GlobalTheory_KvalAgree_coeff_applyD_PIv_of_KvalGe
-- name    : GlobalTheory.KvalAgree.coeff_applyD_PIv_of_KvalGe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:46.49113+00:00
-- url     : https://prove2.me/theorems/35e61e42-d68f-5a64-a563-4bc036dae63c
-- title:
--   Kval Agree: coeff apply D PIv of Kval Ge
-- statement:
--   The Kval Agree construction uses the coeff apply D PIv of Kval Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L304-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L304-L364

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
open Formalism.L2.G.Pend (k0ToC)

theorem GlobalTheory.KvalAgree.coeff_applyD_PIv_of_KvalGe : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl) [NeZero (X.G.P.n' v)] (nu : ZMod (X.G.P.n' v) → YoungDiagram), (∀ s r, (((nu s).rowLen r : ℕ) : ℤ) = X.nuv v (j + 1) (toFin s) (r + 1)) → ∀ (f : MvPowerSeries (X.ZA j) (FormalGroupSystem.K0 p)) (g : ℝ), product_zeroth_first_parts.KvalGe (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) p nu (MvPowerSeries.map (Formalism.L2.G.Pend.k0ToC p) (inLetters (resV (fun z : Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) => (⟨v, z⟩ : X.ZA j)) f))) g → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ), ∃ a : FormalGroupSystem.WW p, MvPolynomial.coeff n (applyD (X.PIv j I v) f) = (p : FormalGroupSystem.K0 p) ^ ⌈g⌉ * algebraMap (FormalGroupSystem.WW p) (FormalGroupSystem.K0 p) a := by sorry
