-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.bSlice_mapDomain_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T22:09:28.253797+00:00
-- url     : https://prove2.me/submissions/6c93be16-39e8-43fc-ab3a-292a68837c75

import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_dd.hex_e6.Def_Formalism_GaussJetBounds_MonoShapeTop
import Definitions.hex_1d.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_NormDetLeOneOfEntries
import Definitions.hex_33.hex_4a.Def_Formalism_GaussJetBounds_GaussJetProofs_MfactEqProdUniv
import Definitions.hex_79.hex_be.Def_Formalism_GaussJetBounds_GaussJetProofs_FirstRowMinorDegreeLeOne
import Theorems.hex_cc.hex_88.Thm_Formalism_DworkPowerSeriesWeights_bSlice_apply
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open MvPolynomial
variable {R : Type u} [CommRing R] {T σ ρ : Type}
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution (e : T × σ → ρ) (he : Function.Injective e) {t t' : T} (h : t ≠ t')
    (u : σ →₀ ℕ) : bSlice e he t (u.mapDomain (fun y => e (t', y))) = 0 := by
  ext y
  rw [bSlice_apply, Finsupp.mapDomain_of_notMem_range]
  · rfl
  · rintro ⟨y', hy'⟩
    exact h (Prod.mk.inj (he hy')).1.symm
end Formalism.DworkPowerSeriesWeights
