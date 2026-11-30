-- Prove2me | Theorems.hex_3b.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_det_pow_sub
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_det_pow_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:38:25.890087+00:00
-- url     : https://prove2.me/theorems/3b0d7b9a-6824-5027-9d11-fbafbce5b6f5
-- title:
--   symbol Generator Data: ph det pow sub
-- statement:
--   The symbol Generator Data construction uses the ph det pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L41-L53

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {A : Type} [CommRing A] {O : Type} [CommRing O] [Algebra O A] (S : Subalgebra O A)

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_det_pow_sub (p : ℕ) [Fact p.Prime] (e : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : ∀ i j, M i j ∈ S) :
    ∃ h ∈ S, (M.map (· ^ p ^ e)).det = M.det ^ (p ^ e) + (p : A) * h := by sorry
