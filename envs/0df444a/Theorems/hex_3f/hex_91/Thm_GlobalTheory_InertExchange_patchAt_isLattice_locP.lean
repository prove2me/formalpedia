-- Prove2me | Theorems.hex_3f.hex_91.Thm_GlobalTheory_InertExchange_patchAt_isLattice_locP
-- name    : GlobalTheory.InertExchange.patchAt_isLattice_locP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:50.468812+00:00
-- url     : https://prove2.me/theorems/3f9195a0-31bb-5f35-914f-9274203b320b
-- title:
--   Inert Exchange: patch At is Lattice loc P
-- statement:
--   The Inert Exchange construction uses the patch At is Lattice loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubmodulePatchAtPrimeIsLatticeLocP.lean#L23-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubmodulePatchAtPrimeIsLatticeLocP.lean#L23-L82

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_4f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
open GlobalTheory GlobalTheory.InertExchange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.InertExchange.patchAt_isLattice_locP (P : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n)) :
    Submodule.IsLattice E A → Submodule.IsLattice E B → Submodule.IsLattice E (patchAt P A B) ∧
      ∀ Q : HeightOneSpectrum (𝓞 E), localization₂ Q.asIdeal (patchAt P A B) = localization₂ Q.asIdeal (if Q = P then A else B) := by sorry
