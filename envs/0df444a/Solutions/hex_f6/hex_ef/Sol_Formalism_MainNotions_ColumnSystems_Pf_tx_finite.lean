-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tx_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:52:06.582943+00:00
-- url     : https://prove2.me/submissions/60cc16d0-add4-4b1c-afc8-e2316452dafa

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_cf.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiK_li
import Theorems.hex_6a.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiK_mem
import Theorems.hex_ce.hex_83.Thm_Formalism_MainNotions_G_GLWeightTheory_homogeneous_multidegree_findim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [CharZero (KK O)] (LL : ChainLetters N) (hli : LinearIndependent O (psiR (r := r) O LL))
    (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg) : Finite (Tx r LL) := by
  have hfd : FiniteDimensional (KK O) (Pol (KK O) r LL.deg) := homogeneous_multidegree_findim LL.deg
  have hle : Submodule.span (KK O) (Set.range (psiR (r := r) (KK O) LL)) ≤ Pol (KK O) r LL.deg :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact (psiK_mem LL hrange x).2)
  have : FiniteDimensional (KK O) (Submodule.span (KK O) (Set.range (psiR (r := r) (KK O) LL))) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.finite_basis (Module.Basis.span (psiK_li LL hli))
end Formalism.MainNotions.ColumnSystems.Pf
