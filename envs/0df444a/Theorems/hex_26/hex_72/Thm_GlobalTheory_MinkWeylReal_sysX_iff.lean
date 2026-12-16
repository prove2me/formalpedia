-- Prove2me | Theorems.hex_26.hex_72.Thm_GlobalTheory_MinkWeylReal_sysX_iff
-- name    : GlobalTheory.MinkWeylReal.sysX_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:48:56.298137+00:00
-- url     : https://prove2.me/theorems/2672fc82-4890-5d07-9988-771c0cced3f3
-- title:
--   Mink Weyl Real: sys X iff
-- statement:
--   The Mink Weyl Real construction uses the sys X iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L272-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L272-L291

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_f4.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GordanIntegerMultiple_ExistsIntMultiple
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkWeylReal
open Finset GordanGenProof

theorem GlobalTheory.MinkWeylReal.sysX_iff {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (A G : Finset (Fin n → ℤ)) (t : Fin n → R) :
    (∀ x ∈ sysX A G, 0 ≤ ∑ i, ((x i : ℚ) : R) * t i) ↔
      (∀ i, 0 ≤ t i) ∧ (∀ a ∈ A, ∑ i, (a i : R) * t i ≤ 0) ∧
        (∀ g ∈ G, ∑ i, (g i : R) * t i = 0) := by sorry
