-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.repIso_of_transp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:48.63441+00:00
-- url     : https://prove2.me/submissions/e434d0dc-27f8-4102-adbf-3fa80cfbf756

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {ρ ρ' : FDRep ℂ (GL ι K)} (h : RepIso (transp e ρ).ρ (transp e ρ').ρ) :
    RepIso ρ.ρ ρ'.ρ := by
  unfold Formalism.IrreducibleCountingLemmas.TYPES.RepIso at h ⊢
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun γ v => ?_⟩
  have h1 := hf (Formalism.IrreducibleCountingLemmas.TYPES.glEquiv K e γ) v
  have h2 : f (ρ.ρ ((Formalism.IrreducibleCountingLemmas.TYPES.glEquiv K e).symm (Formalism.IrreducibleCountingLemmas.TYPES.glEquiv K e γ)) v) =
      ρ'.ρ ((Formalism.IrreducibleCountingLemmas.TYPES.glEquiv K e).symm (Formalism.IrreducibleCountingLemmas.TYPES.glEquiv K e γ)) (f v) := h1
  rw [MulEquiv.symm_apply_apply] at h2
  exact h2
end Formalism.MainNotions.PairedCharacterCondition.RT
