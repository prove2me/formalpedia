-- Prove2me | Theorems.hex_27.hex_a7.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fockK_rename_mul
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.fockK_rename_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:35.64906+00:00
-- url     : https://prove2.me/theorems/27a7005b-c812-4bbc-9d80-d066077d0e93
-- title:
--   Symmetric Form Blocks: fock K rename mul
-- statement:
--   The Symmetric Form Blocks construction uses the fock K rename mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L34-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L34-L91

import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
variable {k σ τ : Type} [Field k] [DecidableEq σ] [DecidableEq τ]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.fockK_rename_mul (e : τ → σ) (he : Function.Injective e) (A B : MvPolynomial τ k) (β β' : σ →₀ ℕ) (c : k)
    (hβ : ∀ x, β (e x) = 0) (hβ' : ∀ x, β' (e x) = 0) :
    Formalism.GM.M.fockK (rename e A * monomial β 1) (rename e B * monomial β' c) =
      if β = β' then c * mfac β * Formalism.GM.M.fockK A B else 0 := by sorry
