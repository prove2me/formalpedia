-- Prove2me | solution 3 for LateralTheory.E.GeometricData.germ_res_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:25:38.578671+00:00
-- url     : https://prove2.me/submissions/ef054a6d-e55b-4ea4-988b-d879d480f5bb

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_0c.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_GeometricDataOfLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.GeometricData
theorem solution {Z : Scheme.{0}} [IsIntegral Z] (U W : Z.Opens) (h : W ≤ U) [Nonempty U] [Nonempty W]
    (s : Γ(Z, U)) : Z.germToFunctionField W (Z.presheaf.map (homOfLE h).op s) = Z.germToFunctionField U s := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold Z.germToFunctionField; try unfold Z.presheaf.map; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
