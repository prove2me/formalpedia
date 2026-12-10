-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.OnePrimeEach.sel_underK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:54.243568+00:00
-- url     : https://prove2.me/submissions/375cff5f-4cb9-453b-9b15-6d217e40d022

import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_87.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemPvSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_30.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfSelectionSplitPlacesBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OnePrimeEach
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Top.Bl.OnePrimeEach
theorem _root_.solution (v : HeightOneSpectrum (𝓞 H.F)) : (sel H v).under (𝓞 H.K) = primeK H (ratP H v) := (sel_mem H v).2
end GlobalTheory.Mem.Top.Bl.OnePrimeEach
