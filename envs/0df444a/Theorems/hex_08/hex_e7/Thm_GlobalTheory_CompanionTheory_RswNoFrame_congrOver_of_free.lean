-- Prove2me | Theorems.hex_08.hex_e7.Thm_GlobalTheory_CompanionTheory_RswNoFrame_congrOver_of_free
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.congrOver_of_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:33:11.975282+00:00
-- url     : https://prove2.me/theorems/08e7fa07-f38f-5079-92c1-4d10b8210dd9
-- title:
--   Rsw No Frame: congr Over of free
-- statement:
--   The Rsw No Frame construction uses the congr Over of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L389-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L389-L406

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU GlobalTheory.MixModel
open PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.CompanionTheory.RswNoFrame.congrOver_of_free (A : Type*) [CommRing A] [Algebra D.host.F A] (ev : AF D.host.F →ₐ[D.host.F] A)
    {B : HSp D} {r t : ℕ} (ε : (Fin t ⊕ Fin t) ⊕ Fin r ≃ Fin B.rank) (b₀ : HermE D r) (hb : b₀.1.det ≠ 0)
    {e : AE D} (he : Algebra.TensorProduct.map ev (AlgHom.id D.host.F D.host.E) e = 1)
    {z : Mx D B.rank r × Mx D B.rank t} (hf : Free e z)
    (h1 : ip B z.1 z.1 = e • rat b₀.1) (h4 : qv B b₀ z = 0) :
    GlobalTheory.HermGlobal.CongrOver (sgE D) A B.gram (hhat ε b₀.1) := by sorry
