-- Prove2me | Theorems.hex_1c.hex_0c.Thm_GlobalTheory_CMSplitValue_not_isOfFinOrder_val_of_tame
-- name    : GlobalTheory.CMSplitValue.not_isOfFinOrder_val_of_tame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:03:52.049767+00:00
-- url     : https://prove2.me/theorems/1c0c5447-c5d6-5daf-9bd9-4fa7c3f223f6
-- title:
--   CMSplit Value: not is Of Fin Order val of tame
-- statement:
--   The CMSplit Value construction uses the not is Of Fin Order val of tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeValueNotFiniteOrder.lean#L20-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeValueNotFiniteOrder.lean#L20-L96

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_5b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhere
import Definitions.hex_49.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsOfFinOrderHeckeCharacterValueCompletelySpli
import Definitions.hex_44.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.CMSplitValue
open WithZero GlobalTheory.CharVal GlobalTheory.Formalism.L2.Col.HostOk

theorem GlobalTheory.CMSplitValue.not_isOfFinOrder_val_of_tame (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) (hgal : IsGalois ℚ E) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    (χ : Formalism.L2.Host.HChar E) (n : InfinitePlace F → ℤ) (ht : ∀ v, χ.TameAt v) (hinf : χ.HasInf (fun w => (τ w).1) n)
    (hn : ∀ w, n w ≠ 0) (p : ℕ) (hp : p.Prime) (W : HeightOneSpectrum (𝓞 E)) (hN : Ideal.absNorm W.asIdeal = p)
    (hsq : (p : 𝓞 E) ∉ W.asIdeal ^ 2) : ¬ IsOfFinOrder (χ.val W) := by sorry
