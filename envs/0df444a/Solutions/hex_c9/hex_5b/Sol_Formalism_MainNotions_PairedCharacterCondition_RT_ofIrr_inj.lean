-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.ofIrr_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:47.246043+00:00
-- url     : https://prove2.me/submissions/688f947c-0c48-46b4-b547-b9171556104d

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
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {g : ℕ} (L : LzData g) {a : ℕ} {τ σ : L.Irr a} (h : L.ofIrr τ = L.ofIrr σ) :
    τ = σ := by
  have h1 : L.cons (L.ofIrr τ) τ := (L.cons_ofIrr τ τ).2 rfl
  rw [h] at h1
  exact (L.cons_ofIrr σ τ).1 h1
end Formalism.MainNotions.PairedCharacterCondition.RT
