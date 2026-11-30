-- Prove2me | solution 1 for GlobalTheory.FinTrace.trSec_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:27:12.523506+00:00
-- url     : https://prove2.me/submissions/f18cbdd9-e613-4725-a2b6-9b8f01ac669f

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Theorems.hex_d1.hex_f4.Thm_GlobalTheory_FinTrace_trFun_app
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
variable {L : LB Y}
namespace GlobalTheory.FinTrace
theorem _root_.solution (r : ℕ) (hr : ∀ V : Y.Opens, IsAffineOpen V → FinFree (f.app V).hom →
      Nontrivial Γ(Y, V) → (letI := (f.app V).hom.toAlgebra; Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) = r)
    (V : Y.Opens) (s : SecOn L V) :
    trSec f V (SecOn.pull L f V s) = (r : Γ(Y, V)) • s :=
  sec_ext fun i => by
    rw [coord_trSec, coord_smul]
    erw [coord_pullSec, resG_appLE]
    rw [map_natCast, ← trFun_app f r hr (coord s i), Scheme.Hom.app_eq_appLE]
end GlobalTheory.FinTrace
