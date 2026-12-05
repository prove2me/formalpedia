-- Prove2me | solution 1 for GlobalTheory.ExportPin.Model.exists_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:38.897975+00:00
-- url     : https://prove2.me/submissions/f2022539-59d0-45c0-9e8c-8430aa798961

import Mathlib
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ZeroDegreeOfPinFor
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_df.hex_cd.Thm_GlobalTheory_HeckeTieCompare_exists_family
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_HeckeTieCompare_scalar_eq
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_IdemPrime_scalar_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportPin GlobalTheory.ExportPin.Model
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (Rl : RealDat3 D A3 Ks) (cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : RatDat D.ntw) (Y : NExpRealS Rl cG S)
namespace GlobalTheory.ExportPin.Model
theorem _root_.solution
    (h : ∀ (i : Fin D.R.m) (P : PlE D.host), Formalism.IndefR.Bridge.SplitOff P (Rl.Sb : Set (Formalism.L2.DIV.Pl D.host.E)) →
      ∀ k : ℕ, k ≤ D.R.r → GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars.RationalHeckeAt Rl.toRealDat i P k) :
    ∃ (f : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j))
      (_ : ∀ j, 1 ≤ j → j ≤ D.R.m → HeckeStabR S j (f j)), Reads Rl cG S Y f := by
  have h' : ∀ (i : Fin D.R.m) (k : ℕ) (P : PlE D.host), ∃ t : Module.End D.what₂.LL (Fin (Rl.nW i) → D.what₂.LL),
      (∀ x ∈ (Rl.FW i).WK, t x ∈ (Rl.FW i).WK) ∧
      (Formalism.IndefR.Bridge.SplitOff P (Rl.Sb : Set (Formalism.L2.DIV.Pl D.host.E)) → k ≤ D.R.r →
        ∀ Rc, GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars.IsCosetSys Rl.toRealDat i P k Rc → GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars.ReadAs Rl.toRealDat i P k Rc t) := by
    intro i k P
    by_cases hc : Formalism.IndefR.Bridge.SplitOff P (Rl.Sb : Set (Formalism.L2.DIV.Pl D.host.E)) ∧ k ≤ D.R.r
    · obtain ⟨t, t1, t2⟩ := h i P hc.1 k hc.2
      exact ⟨t, t2, fun _ _ => t1⟩
    · exact ⟨1, fun x hx => hx, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose t t1 t2 using h'
  obtain ⟨f, hf⟩ := GlobalTheory.HeckeTieCompare.exists_family Rl.toRealDat (WL := S.WL) (fun i => (Y.fi i).e) t
  have e : ∀ (i : Fin D.R.m) k P x, (Y.fi i).e (f ((i : ℕ) + 1) k P x) = t i k P ((Y.fi i).e x) := fun i k P x => by
    rw [← hf i k P, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨f, fun j h1 h2 k P x hx => ?_, fun i k P _ ho hk α R ha hR x => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    let i : Fin D.R.m := ⟨n, h2⟩
    refine ((Y.fi i).wk _).2 ?_
    rw [e i]
    exact t1 i k P _ (((Y.fi i).wk _).1 hx)
  · rw [e, GlobalTheory.HeckeTieCompare.scalar_eq Rl.toRealDat]
    exact t2 i k P ho hk R ⟨α, ha, hR⟩ _
end GlobalTheory.ExportPin.Model
