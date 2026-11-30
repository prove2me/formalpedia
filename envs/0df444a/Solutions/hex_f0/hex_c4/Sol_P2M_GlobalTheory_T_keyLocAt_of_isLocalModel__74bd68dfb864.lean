-- Prove2me | solution 1 for P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:01:47.180079+00:00
-- url     : https://prove2.me/submissions/643ddfc5-2f37-4fce-b22f-12e733f19e8c

import Mathlib
import Definitions.hex_1e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyLocAtOfIsLocalModel
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyLocAtOfIsLocalModelStatement
import Theorems.hex_4c.hex_ec.Thm_GlobalTheory_LamF_keyLocAt_of_isLocalModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (p : HeightOneSpectrum (𝓞 K)) (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K), KeyPow.IsLocalModel x p a M → IsLocGen p a T.I → IsLocGen p M.det abelian₂.I → KeyLocAt x T abelian₂ p := by
  first | exact @GlobalTheory.LamF.keyLocAt_of_isLocalModel | exact GlobalTheory.LamF.keyLocAt_of_isLocalModel | (intros; apply GlobalTheory.LamF.keyLocAt_of_isLocalModel <;> assumption)
end _root_.GlobalTheory.T
