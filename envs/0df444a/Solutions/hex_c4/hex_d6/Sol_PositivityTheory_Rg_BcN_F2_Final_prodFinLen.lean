-- Prove2me | solution 1 for PositivityTheory.Rg.BcN.F2.Final.prodFinLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:32:21.727597+00:00
-- url     : https://prove2.me/submissions/f810367a-0b12-4529-9e5e-bff7fdc282c1

import Definitions.hex_5b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructureStatement
import Definitions.hex_38.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProductsStatement
import Mathlib
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_b2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsolateRepresentationAtCharacterStatement
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
import Definitions.hex_94.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotientsStatement
import Definitions.hex_4a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocFinal
import Theorems.hex_c7.hex_34.Thm_GlobalTheory_T_finite_length_of_products


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcN PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcN.F2.Final
open PositivityTheory.Rg.BcN.F2
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (ι : Type) [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.Rg.BcN.F2.Final
theorem _root_.solution : ProdFinLen F ι := GlobalTheory.T.finite_length_of_products F ι
end PositivityTheory.Rg.BcN.F2.Final
