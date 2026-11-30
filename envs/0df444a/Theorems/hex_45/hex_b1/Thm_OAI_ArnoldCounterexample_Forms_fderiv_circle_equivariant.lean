-- Prove2me | Theorems.hex_45.hex_b1.Thm_OAI_ArnoldCounterexample_Forms_fderiv_circle_equivariant
-- name    : OAI.ArnoldCounterexample.Forms.fderiv_circle_equivariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:31:53.090158+00:00
-- url     : https://prove2.me/theorems/45b1dc03-5609-4e18-a3e1-4e219643a5cc
-- title:
--   Circle-equivariant maps intertwine the infinitesimal circle actions: $dF(z)[iz]=iF(z)$
-- statement:
--   Let $m,n\in\mathbb{N}$, $F:\mathbb{C}^m\to\mathbb{C}^n$ real-differentiable, and $z\in\mathbb{C}^m$ such that $F(\alpha z)=\alpha F(z)$ for every $\alpha\in\mathbb{C}$ with $|\alpha|=1$. Then
--   $$
--   dF(z)[\,i z\,]=i\,F(z).
--   $$
--
--   The derivative of an equivariant map sends the generator of the circle action at $z$ to the generator at $F(z)$. This is the infinitesimal form of equivariance, derived here from the global one.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/Arnold/Volume.lean#L142-L160

import Mathlib
import Definitions.hex_58.hex_43.Def_ArnoldCounterexample
import Definitions.hex_a3.hex_bf.Def_OAI_Geometry_Arnold_Involution
import Definitions.hex_e6.hex_c8.Def_OAI_Geometry_Arnold_Projective
import Definitions.hex_b8.hex_20.Def_OAI_Geometry_Arnold_Rotation
import Definitions.hex_cb.hex_e5.Def_OAI_Geometry_Arnold_Tangent
import Definitions.hex_bd.hex_03.Def_OAI_Geometry_Arnold_Haar
import Definitions.hex_e1.hex_22.Def_OAI_Geometry_Arnold_Differentiation
import Definitions.hex_f9.hex_b6.Def_OAI_Geometry_Arnold_Orbit
import Definitions.hex_8e.hex_3a.Def_OAI_Geometry_Arnold_Symplectic
import Definitions.hex_4d.hex_93.Def_OAI_Geometry_Arnold_Coordinates
import Definitions.hex_aa.hex_25.Def_OAI_Geometry_Arnold_Extension
import Definitions.hex_47.hex_bf.Def_OAI_Geometry_Arnold_Deformation
import Definitions.hex_86.hex_ea.Def_OAI_Geometry_Arnold_Exterior
import Definitions.hex_df.hex_72.Def_OAI_Geometry_Arnold_Homotopy
import Definitions.hex_5e.hex_92.Def_OAI_Geometry_Arnold_Volume

open OAI OAI.ArnoldCounterexample OAI.ArnoldCounterexample.Forms
universe uE uF
open scoped BigOperators ContDiff
open MeasureTheory Set Filter
open scoped Matrix.Norms.Operator
open scoped Topology
open Function
open ContinuousAlternatingMap
open ContinuousAlternatingMap

theorem OAI.ArnoldCounterexample.Forms.fderiv_circle_equivariant {m n : ℕ} (F : CSpace m → CSpace n)
    (hF : Differentiable ℝ F) (z : CSpace m)
    (hphase : ∀ a : ℂ, Complex.normSq a = 1 → F (a • z) = a • F z) :
    fderiv ℝ F z (Complex.I • z) = Complex.I • F z := by sorry
