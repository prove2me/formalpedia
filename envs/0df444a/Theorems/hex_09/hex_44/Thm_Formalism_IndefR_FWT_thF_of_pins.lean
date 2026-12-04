-- Prove2me | Theorems.hex_09.hex_44.Thm_Formalism_IndefR_FWT_thF_of_pins
-- name    : Formalism.IndefR.FWT.thF_of_pins
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:21:18.165166+00:00
-- url     : https://prove2.me/theorems/0944150e-b330-5195-889f-f440d01b8cbf
-- title:
--   FWT: th F of pins
-- statement:
--   The FWT construction uses the th F of pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ThPinsR.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ThPinsR.lean#L167-L171

import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
  {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ)

theorem Formalism.IndefR.FWT.thF_of_pins {t : T0} {Cl : Type} [Fintype Cl] {h : Cl → GA D (Vc D i)} {c0' : VsV D i K' →ₛₗ[σ'] (R.cV i).W}
    {v₀ : (R.MW i (sg0 D A)).Vec} {thAd : (Cl → VsV D i K') → AutQ (Wc D i) → ℂ} (hP : PlaceEx R i t h c0')
    (hT : ThAdIs R i t h c0' v₀ thAd) (x₀ : A.fam.amb.FL i t) :
    ∃ x, Place R i t h c0' (jVx R i t x₀) x ∧ thAd x = onQ (Wc D i) (R.thF i t (jVx R i t x₀) v₀) := by sorry
