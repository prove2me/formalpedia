-- Prove2me | Theorems.hex_10.hex_a5.Thm_PositivityTheory_RgEis_So_sgOne_hd
-- name    : PositivityTheory.RgEis.So.sgOne_hd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:35:30.308219+00:00
-- url     : https://prove2.me/theorems/10a51d69-e7bb-5db2-a67c-fa356e377875
-- title:
--   So: sg One hd
-- statement:
--   The So construction uses the sg One hd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/SgOneHd.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/SgOneHd.lean#L23-L32

import Definitions.hex_ac.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_SgOneOfParts
import Definitions.hex_8b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistOfSectionLaw
import Definitions.hex_fe.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JMapVal
import Definitions.hex_b4.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Jtop
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Jcpt
import Definitions.hex_8e.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabLine
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Definitions.hex_45.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JCh
import Definitions.hex_04.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHtHalfSub
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Definitions.hex_df.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapHalfTr
import Definitions.hex_42.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Brat
import Definitions.hex_4f.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleMapMemIntAdIff
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Definitions.hex_df.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_BlgOfDict
import Definitions.hex_b0.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinIdele
import Definitions.hex_f8.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCM
import Definitions.hex_02.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_SgOneHd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgEis PositivityTheory.RgEis.So

theorem PositivityTheory.RgEis.So.sgOne_hd : SecLaw → WallLaw → Scale → StdGood → Dict → DictInf → CMGood → GrpTop → BdetLaw → ExtLaw → ParLaw →
    MirGen → SgOne := by sorry
