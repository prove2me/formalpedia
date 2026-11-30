-- Prove2me | solution 1 for Matrix.singularValues_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:04.233218+00:00
-- url     : https://prove2.me/submissions/7cb49e7e-4602-422a-8819-5d4bb7b3523f

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) : Antitone A.singularValues :=
  A.toEuclideanLin.singularValues_antitone
end Matrix
