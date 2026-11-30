-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__jZero_basis_93fa4003ffee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:33.329899+00:00
-- url     : https://prove2.me/submissions/6f898fed-b88c-42e9-ad01-1d54b232d97b

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (embLL : K →+* ℂ) :
    LinearIndependent ℂ (fun i => jZero K embLL ((zeroHLat K).b i)) ∧
      Submodule.span ℂ (Set.range (fun i => jZero K embLL ((zeroHLat K).b i))) = ⊤ :=
  ⟨by have : IsEmpty (zeroHLat K).ι := inferInstanceAs (IsEmpty (Fin 0)); exact linearIndependent_empty_type,
    Subsingleton.elim _ _⟩
end Formalism.BasicNotions.Examples₂
