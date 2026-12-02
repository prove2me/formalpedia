-- Prove2me | solution 1 for P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:37:46.384448+00:00
-- url     : https://prove2.me/submissions/04bbb474-019c-48d0-b3ba-104d54090d4a

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_9d.hex_82.Thm_P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution : 0 ≤ A.Λ :=
  A.Λ_pos.le
end DeGiorgi.EllipticCoeff
