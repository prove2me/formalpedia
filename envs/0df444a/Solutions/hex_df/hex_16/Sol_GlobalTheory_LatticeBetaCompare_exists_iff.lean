-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.exists_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:42:18.224408+00:00
-- url     : https://prove2.me/submissions/efd2da54-cac5-45a8-b0e8-5d220beb03bb

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_e4.hex_8e.Thm_GlobalTheory_LatticeBetaCompare_beta_iff
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_GenusLatCompare_trivAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (n bad : ℕ) :
    (∀ Λ : GenLat E n, Λ.Unimod → Λ.TrivAt bad →
      ∃ β : c.F, β ≠ 0 ∧ BetaIs (Dw := Dw) c Λ β ∧ BetaAbs (Dw := Dw) c Λ β) ↔
    ∀ Λ : Lat E n, Λ.SelfDual → Λ.StdAt bad → ∃ β : c.F, IsBeLat Dw c Λ β := by
  constructor
  · intro h Λ h1 h2
    exact (h _ ((unimod_iff Λ).2 h1) ((trivAt_iff Λ bad).2 h2)).imp fun β => (beta_iff Dw c Λ β).1
  · intro h Γ h1 h2
    obtain ⟨Λ, rfl⟩ : ∃ Λ : Lat E n, toGen Λ = Γ := ⟨latEquiv.symm ⟨Γ, isLat_of_unimod Γ h1⟩, rfl⟩
    exact (h Λ ((unimod_iff Λ).1 h1) ((trivAt_iff Λ bad).1 h2)).imp fun β => (beta_iff Dw c Λ β).2
end GlobalTheory.LatticeBetaCompare
