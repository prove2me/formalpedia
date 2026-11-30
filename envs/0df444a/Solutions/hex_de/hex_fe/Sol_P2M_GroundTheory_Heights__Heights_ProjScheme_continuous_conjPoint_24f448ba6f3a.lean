-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_continuous_conjPoint_24f448ba6f3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:09.402886+00:00
-- url     : https://prove2.me/submissions/353dac26-6a5d-4c45-9296-60ee0fd0901c

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] ProjScheme.isClosedImmersion
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
variable (X : ProjScheme A N)
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (ρ : A →+* ℂ) : Continuous (X.conjPoint ρ) :=
  (CP.continuous_conj.comp continuous_subtype_val).subtype_mk _
end GroundTheory.Heights₂.Heights.ProjScheme
