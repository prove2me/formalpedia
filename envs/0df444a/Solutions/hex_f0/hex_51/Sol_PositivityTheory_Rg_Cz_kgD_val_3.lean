-- Prove2me | solution 3 for PositivityTheory.Rg.Cz.kgD_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:18.314066+00:00
-- url     : https://prove2.me/submissions/776a00a1-24e1-45bb-8ec0-7c0ff4b34332

import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
import Definitions.hex_c3.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCxDmatConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]
theorem solution (Z : Matrix (Fin a) (Fin a) (Cinf E)) (hZ : star Z = -Z) (Y : Herm E a) :
    (kgD Z hZ Y).1 = Z * Y.1 - Y.1 * Z := by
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
  | (try unfold kgD; first | rfl | simp_all | ring | omega | grind | aesop)
