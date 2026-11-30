-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.ExpDat.Max.eq_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:29:40.060057+00:00
-- url     : https://prove2.me/submissions/8c88a272-1357-4ced-aa89-8c2bf8f18492

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
variable (Y)
variable {Y}
namespace Formalism.MainNotions.IntegralHeckeForms
namespace ExpDat.Max
theorem _root_.solution {E : ExpDat Y} (hM : E.Max) (hI : IsotypicPartsInternalDirectSum Y E) (hT : admT4 Y E) (i : X.Tw) (hi : X.NonzeroIndexPlace i)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool) : E.Dat0 i j b = {a | DatOk Y i j b a} := by
  ext a
  constructor
  · intro ha
    show DatOk Y i j b a
    unfold DatOk
    refine ⟨E.theta_base_equivariant i j b a ha, (hI i hi j hj b).2.2.2.2.1 a ha,
      fun k Q ψ hψ hu => (hI i hi j hj b).2.2.2.2.2 k Q ψ hψ hu a ha, ?_⟩
    intro k Q ψ hψ x hx
    have hle := hT i hi j hj b k Q ψ hψ {a} (Set.singleton_subset_iff.mpr ha)
    exact hle (Submodule.subset_span (Set.mem_biUnion (Set.mem_singleton a) hx))
  · intro ha
    exact hM i j hj b a ha
end ExpDat.Max
end Formalism.MainNotions.IntegralHeckeForms
