-- Prove2me | Theorems.hex_48.hex_43.Thm_P2M_GlobalTheory_PBFc_phi___adb27bb604ff
-- name    : P2M_GlobalTheory_PBFc_phi___adb27bb604ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T01:32:22.290116+00:00
-- url     : https://prove2.me/theorems/48436a11-3714-4e22-829e-65045b590d02
-- title:
--   P2 M Global Theory PBFc phi   adb27bb604ff: P2 M Global Theory PBFc phi   adb27bb604ff
-- statement:
--   The P2 M Global Theory PBFc phi   adb27bb604ff construction uses the P2 M Global Theory PBFc phi   adb27bb604ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsStrictlyLE.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsStrictlyLE.lean#L26-L38

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_03.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRuleStatement
import Definitions.hex_13.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductVanishingAboveDegree
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductAlexanderWhitneyFormula
import Definitions.hex_fa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleClassesPullbackCup
import Definitions.hex_b6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleSimplicialLevelsCup
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.PBFc
open GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ
variable (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc}
  (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B) (i : ℤ)

theorem P2M_GlobalTheory_PBFc_phi___adb27bb604ff (z : ∀ j : Fin N, Cocycle ((chains (ZMod q)).obj B) (res _ (tw q ((j : ℕ) : ℤ))) (2 * ((j : ℕ) : ℤ)))
    (n m : ℤ) (hnm : n + 1 = m)
    (α : ∀ j : Fin N, Cochain ((chains (ZMod q)).obj E) (res _ (tw q (i - ((j : ℕ) : ℤ)))) (n - 2 * ((j : ℕ) : ℤ))) :
    phi q V ℓ i (fun j => (z j).1) m (fun j => δ (n - 2 * ((j : ℕ) : ℤ)) (m - 2 * ((j : ℕ) : ℤ)) (α j)) =
      δ n m (phi q V ℓ i (fun j => (z j).1) n α) := by sorry

alias «GlobalTheory».«PBFc».«phi_δ» := P2M_GlobalTheory_PBFc_phi___adb27bb604ff
