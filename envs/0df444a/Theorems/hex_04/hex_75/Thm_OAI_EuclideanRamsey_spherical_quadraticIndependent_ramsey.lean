-- Prove2me | Theorems.hex_04.hex_75.Thm_OAI_EuclideanRamsey_spherical_quadraticIndependent_ramsey
-- name    : OAI.EuclideanRamsey.spherical_quadraticIndependent_ramsey
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T12:33:37.064112+00:00
-- url     : https://prove2.me/theorems/0475e91f-b58f-47ee-891a-70a06cbcd8fb
-- title:
--   Spherical configurations with independent quadratic rows are Ramsey
-- statement:
--   Let $a_0,\dots,a_{s-1}\in\mathbb R^d$ with $s>0$ be distinct and affinely spanning $\mathbb R^d$, and suppose they lie on a sphere. Let $K$ be their coordinate field and $\tilde a_i=(1,a_{i1},\dots,a_{id})$. If the quadratic rows $\bigl(\tilde a_i(p)\tilde a_i(q)\bigr)_{p,q}$ are linearly independent over $K$, then
--   $$
--   a\ \text{is Ramsey}.
--   $$
--
--   This sufficient condition is the route by which small spherical configurations are shown to be Ramsey.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/Quadratic.lean#L220-L241

import Mathlib
import Definitions.hex_f4.hex_4f.Def_EuclideanRamseyCircle
import Definitions.hex_e0.hex_04.Def_OAI_Combinatorics_EuclideanRamsey_Model__EuclideanRamseyCircle
import Definitions.hex_e7.hex_c5.Def_OAI_Combinatorics_EuclideanRamsey_CircleInterpolation
import Definitions.hex_9f.hex_5e.Def_OAI_Combinatorics_EuclideanRamsey_CircleRows
import Definitions.hex_42.hex_50.Def_OAI_Combinatorics_EuclideanRamsey_CircleExtension
import Definitions.hex_d6.hex_ff.Def_OAI_Combinatorics_EuclideanRamsey_TensorNecessity__EuclideanRamseyCircle
import Definitions.hex_ca.hex_c8.Def_OAI_Combinatorics_EuclideanRamsey_TensorDescent__EuclideanRamseyCircle
import Definitions.hex_78.hex_31.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingKernel__EuclideanRamseyCircle
import Definitions.hex_fb.hex_2f.Def_OAI_Combinatorics_EuclideanRamsey_Hessian__EuclideanRamseyCircle
import Definitions.hex_f6.hex_d3.Def_OAI_Combinatorics_EuclideanRamsey_DifferentialSplitting__EuclideanRamseyCircle
import Definitions.hex_aa.hex_da.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingMatrix__EuclideanRamseyCircle
import Definitions.hex_79.hex_48.Def_OAI_Combinatorics_EuclideanRamsey_LatticeMoments__EuclideanRamseyCircle
import Definitions.hex_59.hex_b2.Def_OAI_Combinatorics_EuclideanRamsey_Discretization__EuclideanRamseyCircle
import Definitions.hex_fd.hex_e5.Def_OAI_Combinatorics_EuclideanRamsey_AdicLifting__EuclideanRamseyCircle
import Definitions.hex_93.hex_59.Def_OAI_Combinatorics_EuclideanRamsey_TensorPresentation__EuclideanRamseyCircle
import Definitions.hex_e7.hex_14.Def_OAI_Combinatorics_EuclideanRamsey_SignedRows__EuclideanRamseyCircle
import Definitions.hex_9d.hex_a8.Def_OAI_Combinatorics_EuclideanRamsey_FiniteEuclidean__EuclideanRamseyCircle
import Definitions.hex_a9.hex_13.Def_OAI_Combinatorics_EuclideanRamsey_PathFractions__EuclideanRamseyCircle
import Definitions.hex_13.hex_05.Def_OAI_Combinatorics_EuclideanRamsey_DerivedFractions__EuclideanRamseyCircle
import Definitions.hex_d5.hex_68.Def_OAI_Combinatorics_EuclideanRamsey_PathWords__EuclideanRamseyCircle
import Definitions.hex_03.hex_15.Def_OAI_Combinatorics_EuclideanRamsey_UltrafilterStrings__EuclideanRamseyCircle
import Definitions.hex_ee.hex_3f.Def_OAI_Combinatorics_EuclideanRamsey_PathSynchronization__EuclideanRamseyCircle
import Definitions.hex_08.hex_6e.Def_OAI_Combinatorics_EuclideanRamsey_CornerGroup__EuclideanRamseyCircle
import Definitions.hex_b2.hex_00.Def_OAI_Combinatorics_EuclideanRamsey_ColoringCompactness__EuclideanRamseyCircle
import Definitions.hex_9b.hex_f4.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyCircle
import Definitions.hex_7b.hex_3b.Def_OAI_Combinatorics_EuclideanRamsey_OrbitAveraging__EuclideanRamseyCircle
import Definitions.hex_78.hex_ed.Def_OAI_Combinatorics_EuclideanRamsey_CorrectionPaths__EuclideanRamseyCircle
import Definitions.hex_fe.hex_cb.Def_OAI_Combinatorics_EuclideanRamsey_Quadratic__EuclideanRamseyCircle

open OAI OAI.EuclideanRamsey
open scoped TensorProduct BigOperators RealInnerProductSpace Matrix

theorem OAI.EuclideanRamsey.spherical_quadraticIndependent_ramsey {s d : ℕ} (a : Fin s → Space d)
    (hs : 0 < s) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent (Coeff a)
      (fun i : Fin s => fun q : Option (Fin d) × Option (Fin d) =>
        augmented a i q.1 * augmented a i q.2)) : Ramsey a := by sorry
