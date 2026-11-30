-- Prove2me | Theorems.hex_39.hex_70.Thm_UpperTheory_V_Pa_Det_w1sAct
-- name    : UpperTheory.V.Pa.Det.w1sAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:45.180371+00:00
-- url     : https://prove2.me/theorems/39707495-ef83-540a-abf7-f7b28ea92e30
-- title:
--   Det: w1s Act
-- statement:
--   The Det construction uses the w1s Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/ConstantAndLinearPartsZeroOfMem.lean#L157-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/ConstantAndLinearPartsZeroOfMem.lean#L157-L246

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_aa.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SubMulAddEpM
import Definitions.hex_66.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_W1sMem
import Definitions.hex_57.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConstantAndLinearPartsZeroOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open IsLocalRing UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.w1sAct :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} {x : NP F n} (k : Kap x) (X : Type) [CommRing X] [Algebra x.A X] (Z : Matrix (Fin n) (Fin n) (DD X k.g)), Z ∈ pairedDualFirstOrderDualMatrixSpace n x.A X k.g x.a → ∀ g, k.ρ1 X g * Z * k.ρ1 X g⁻¹ ∈ pairedDualFirstOrderDualMatrixSpace n x.A X k.g x.a ∧ (∀ j, ep'M j (k.ρ1 X g * Z * k.ρ1 X g⁻¹) = x.ρX X g * ep'M j Z * x.ρX X g⁻¹) ∧ etaM (k.ρ1 X g * Z * k.ρ1 X g⁻¹) = x.ρX X g * etaM Z * x.ρX X g⁻¹ + ∑ j, ((k.κ j g).map (algebraMap x.A X) * (x.ρX X g * ep'M j Z * x.ρX X g⁻¹) - (x.ρX X g * ep'M j Z * x.ρX X g⁻¹) * (k.κ j g).map (algebraMap x.A X)) ∧ (Z * k.ρ1 X g).trace.eta = (etaM Z * x.ρX X g).trace + ∑ j, (ep'M j Z * (k.κ j g).map (algebraMap x.A X) * x.ρX X g).trace := by sorry
