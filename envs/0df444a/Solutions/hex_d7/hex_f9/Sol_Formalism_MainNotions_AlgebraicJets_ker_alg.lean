-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.ker_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:58.069302+00:00
-- url     : https://prove2.me/submissions/97384e5a-80e5-4e16-88ce-803113efafde

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_12.hex_52.Thm_Formalism_MainNotions_StandardLatticesGL3_admissible_self_dual_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ) (h0 : t0Ex D) (ha : useAlg D)
    (ht : natTie D cc δ e) {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} (O : GL3Theta.LiftObj D C) (i : ℕ)
    (hN : Even (D.R.N i)) (hN' : Even (D.R.N (i + 1)))
    (hK : ∀ c c', GL3Theta.IsKer D (tor0 D cc δ) e O.S (O.lat i c).1 (O.lat (i + 1) c').1 (O.Th i c c')) :
    ∀ c c', CoefIn D (O.Th i c c') Qbar := by
  intro c c'
  obtain ⟨n, r, t, hr, -, ht', hΘ⟩ := hK c c'
  obtain ⟨⟨t0, ht0⟩, -⟩ := h0 cc δ hc
  have hA : admitted D (D.R.N i) (D.R.N (i + 1)) (O.lat i c).1 (O.lat (i + 1) c').1 := ⟨hN, hN', (O.lat i c).2, (O.lat (i + 1) c').2⟩
  rw [hΘ]
  exact (ha cc δ hc t0 ht0 _ _ _ _ (admissible_self_dual_even hA).1 (admissible_self_dual_even hA).2.1 (admissible_self_dual_even hA).2.2 _ (ht t0 ht0 _ _ _ _ hA)).2.2.1
    n r t hr fun k => by
      obtain ⟨a, ha0, -, hat⟩ := ht' k
      exact ⟨a, ha0, hat⟩
end Formalism.MainNotions.AlgebraicJets
