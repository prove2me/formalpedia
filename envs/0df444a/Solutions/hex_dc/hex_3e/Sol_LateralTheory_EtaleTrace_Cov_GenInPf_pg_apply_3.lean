-- Prove2me | solution 3 for LateralTheory.EtaleTrace.Cov.GenInPf.pg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:10:31.504865+00:00
-- url     : https://prove2.me/submissions/a2d613a8-350a-4907-bc75-928db5635bc0

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}
theorem solution {X : Scheme.{0}} [IsIntegral X] (ι : X ⟶ PN k N) (U : (PN k N).Opens)
    (hU : genericPoint X ∈ ι ⁻¹ᵁ U) (s : Γ(PN k N, U)) :
    pg ι U hU s = X.presheaf.germ _ (genericPoint X) hU (ι.app U s) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold X.presheaf.germ; try unfold genericPoint; try unfold app; first | rfl | simp_all | ring | omega | grind | aesop)
