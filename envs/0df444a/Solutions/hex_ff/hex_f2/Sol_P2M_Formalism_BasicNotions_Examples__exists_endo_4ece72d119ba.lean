-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exists_endo_4ece72d119ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:29.547005+00:00
-- url     : https://prove2.me/submissions/e5ff3ed3-604c-4134-bd1e-44cc1193439d

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Theorems.hex_d4.hex_03.Thm_P2M_Formalism_BasicNotions_Examples__exists_hom_of_basis_6e567ea61787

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
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution {L C : Type} [Field L] [NumberField L] [Field C] [CharZero C] [IsAlgClosed C]
    (a b : L →+* C) : ∃ α : C →+* C, α.comp a = b := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ C
  have ind : ∀ f : L →+* C, letI := f.toAlgebra; IsTranscendenceBasis L ((↑) : s → C) := fun f => by
    let _ := f.toAlgebra
    have : IsScalarTower ℚ L C := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L).mp hs
  obtain ⟨α⟩ := @exists_hom_of_basis L C C s _ _ _ a.toAlgebra b.toAlgebra _ _ _ (ind a) (ind b).1
  exact ⟨@AlgHom.toRingHom L C C _ _ _ a.toAlgebra b.toAlgebra α,
    RingHom.ext fun x => @AlgHom.commutes L C C _ _ _ a.toAlgebra b.toAlgebra α x⟩
end Formalism.BasicNotions.Examples₂
