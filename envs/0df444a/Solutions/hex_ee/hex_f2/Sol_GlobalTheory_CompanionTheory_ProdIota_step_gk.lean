-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ProdIota.step_gk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:02.804941+00:00
-- url     : https://prove2.me/submissions/3602f410-f29b-4f82-9bb2-d1a7257504ce

import Mathlib
import Definitions.hex_71.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_ProdIotaRev
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
import Theorems.hex_55.hex_a5.Thm_GlobalTheory_CompanionTheory_ProdIota_typeTame_invTranspose
import Theorems.hex_44.hex_31.Thm_GlobalTheory_GelfandKazhdan_equiv_contra
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdIota
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ProdIota
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (y : IrrGL k) :
    Nonempty (Representation.Equiv (y.rep.comp (GlobalTheory.TypeTame.invTranspose y.1)) (contra y.rep)) := by
  rw [typeTame_invTranspose]
  exact GlobalTheory.GelfandKazhdan.equiv_contra k _ _ _ (hA k _ _ _ y.2.rep.smooth y.2.rep.irr) y.2.rep.irr
end GlobalTheory.CompanionTheory.ProdIota
