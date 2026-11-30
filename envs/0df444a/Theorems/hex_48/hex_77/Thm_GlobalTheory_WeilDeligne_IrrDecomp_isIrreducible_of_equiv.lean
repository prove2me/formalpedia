-- Prove2me | Theorems.hex_48.hex_77.Thm_GlobalTheory_WeilDeligne_IrrDecomp_isIrreducible_of_equiv
-- name    : GlobalTheory.WeilDeligne.IrrDecomp.isIrreducible_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:34:47.113132+00:00
-- url     : https://prove2.me/theorems/4877add3-b928-5983-9d6a-fdaabd530f71
-- title:
--   Irr Decomp: is Irreducible of equiv
-- statement:
--   The Irr Decomp construction uses the is Irreducible of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonodromyFreeSumIrreducibles.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonodromyFreeSumIrreducibles.lean#L13-L40

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_72.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStableIsCompl
import Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
  GlobalTheory.LocLanglands Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.IrrDecomp

theorem GlobalTheory.WeilDeligne.IrrDecomp.isIrreducible_of_equiv {G V V' : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    (e : V ≃ₗ[ℂ] V') (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (hρ : ρ.IsIrreducible) :
    ρ'.IsIrreducible := by sorry
