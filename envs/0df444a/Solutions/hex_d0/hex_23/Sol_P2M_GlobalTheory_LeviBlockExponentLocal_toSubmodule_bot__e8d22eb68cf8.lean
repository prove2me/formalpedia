-- Prove2me | solution 1 for P2M_GlobalTheory_LeviBlockExponentLocal_toSubmodule_bot__e8d22eb68cf8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:53.929787+00:00
-- url     : https://prove2.me/submissions/bafdd67a-2db0-4393-b43d-f175318221da

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
namespace GlobalTheory.LeviBlockExponentLocal
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl
end GlobalTheory.LeviBlockExponentLocal
