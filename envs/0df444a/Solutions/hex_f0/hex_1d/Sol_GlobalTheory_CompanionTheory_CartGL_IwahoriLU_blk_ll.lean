-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CartGL.IwahoriLU.blk_ll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:37:28.081172+00:00
-- url     : https://prove2.me/submissions/2ba4d1d3-d719-418f-994a-e7f99b6c9f9a

import Mathlib
import Definitions.hex_32.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EntryMulSubOne
import Definitions.hex_21.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorizationBis
import Definitions.hex_61.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NearIdentityUpperLowerFactorization
import Theorems.hex_49.hex_69.Thm_GlobalTheory_CompanionTheory_CartGL_IwahoriLU_blk_cc
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_CompanionTheory_CartGL_IwahoriLU_blk_cl
import Theorems.hex_78.hex_6f.Thm_GlobalTheory_CompanionTheory_CartGL_IwahoriLU_blk_lc
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil


attribute [local simp] GlobalTheory.CompanionTheory.CartGL.IwahoriLU.blk_cc
attribute [local simp] GlobalTheory.CompanionTheory.CartGL.IwahoriLU.blk_cl
attribute [local simp] GlobalTheory.CompanionTheory.CartGL.IwahoriLU.blk_lc

set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CartGL GlobalTheory.CompanionTheory.CartGL.IwahoriLU
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] {n : ℕ}
omit [IsUltrametricDist L]
namespace GlobalTheory.CompanionTheory.CartGL.IwahoriLU
theorem _root_.solution (P : Matrix (Fin n) (Fin n) L) (b c : Fin n → L) (d : L) :
    blk P b c d (Fin.last n) (Fin.last n) = d := by simp [blk]
end GlobalTheory.CompanionTheory.CartGL.IwahoriLU
