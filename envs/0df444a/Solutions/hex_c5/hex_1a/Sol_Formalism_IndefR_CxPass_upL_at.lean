-- Prove2me | solution 1 for Formalism.IndefR.CxPass.upL_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:01:33.788846+00:00
-- url     : https://prove2.me/submissions/0fa30121-5423-4252-9759-052f78a1ff93

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_1f.hex_8c.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_range_opV
import Theorems.hex_a9.hex_34.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_fixE
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_a0.hex_d0.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_goodAt_idem
import Theorems.hex_85.hex_25.Thm_Formalism_IndefR_CxPass_LevelOperators_goodAt_bot
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq
import Theorems.hex_6e.hex_ed.Thm_Formalism_IndefR_CxPass_lift_good_part_complex_eq_range
import Theorems.hex_1b.hex_e9.Thm_Formalism_IndefR_Cx_BlockGood_toF_mem_goodR
import Theorems.hex_b3.hex_dd.Thm_Formalism_IndefR_Cx_CxData_lin_mem
import Theorems.hex_b2.hex_38.Thm_Formalism_IndefR_Cx_CxData_tC_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution {s : ℕ} (hok : A.fam.Ok s) {gW : ∀ j, Representation ℂ G (X.W j)}
    (Hs : ∀ j t, Hyp A.fam.base.v0.embedding (X.jL j t) (A.fam.L j t).r (fun g => X.opLC j t (Sum.inr g)) (gW j)
      (X.θ' j t))
    {cv : CrdV A.fam.amb} {b : Bool} (P : Subgroup G) (ψ : P →* Kˣ)
    (hv : ∀ j t, cv.v0L X.zs b j t = BlockGood.goodR (A.fam.L j t) (A.fam.lvlA P ψ))
    (hE : LevTypeL A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gW b P ψ) :
    X.UpLevL cv b := by
  intro j t
  rintro _ ⟨w, hw, rfl⟩
  rw [hE j] at hw
  obtain ⟨hwg, hty⟩ := hw
  rw [lift_good_part_complex_eq_range (Hs j t) (hv j t)]
  refine (Hs j t).up A.fam.X P ψ⁻¹ _ ?_ ?_
  · have hle : WgL A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) j ≤
        LinearMap.ker (opV A.fam.base.v0.embedding (fun g => gW j g) (idemOf A.fam.X) - LinearMap.id) := by
      refine iSup_le fun t' => ?_
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, X.tC_eq]
      have hw' : lin (X.uL (crdOf A ⊥ 1 P1 ψ1 Dc Sp Zsc) false j t') c ∈
          LinearMap.range (opV A.fam.base.v0.embedding (fun g => X.opLC j t' (Sum.inr g))
            (goodAt (A.fam.lvlA ⊥ 1).X (A.fam.lvlA ⊥ 1).P (A.fam.lvlA ⊥ 1).ψ)) := by
        rw [(Hs j t').range_opV, ← goodR_eq]
        refine CxData.lin_mem (fun k => ?_) c
        exact Submodule.subset_span ⟨_, BlockGood.toF_mem_goodR (A.fam.L j t')
          (A.fam.lvlA ⊥ 1) (X.zs.Zl j t') _, rfl⟩
      have h3 := (Hs j t').fixE _ (opF_goodAt_idem _ (A.fam.lvlA ⊥ 1).X hok.irr _ _) hw'
      rwa [show goodAt (A.fam.lvlA ⊥ 1).X (A.fam.lvlA ⊥ 1).P (A.fam.lvlA ⊥ 1).ψ = idemOf A.fam.X from
        goodAt_bot A.fam.X _] at h3
    have h4 := hle hwg
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h4
    exact h4
  · intro h
    have h3 := (Submodule.mem_iInf _).1 hty h
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h3
    exact h3
end Formalism.IndefR.CxPass
