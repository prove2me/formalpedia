-- Prove2me | solution 1 for Formalism.IndefR.Seed.seedQ_of_NTM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:56.623143+00:00
-- url     : https://prove2.me/submissions/0778c1a8-dc8b-41d8-9609-c7aa7194b579

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Seed
theorem _root_.solution {F : Face3 D A3} {ψ : AddChar (AF D.host.F) ℂ} {L : LevCh D T} {MW : ∀ i σ, DSModel (Wc D i) (parAt (Wc D i) σ)}
    {eG : G ≃* G0 L.Pg D.R.r} {MX : DSModel D.sp.X' (parB (Ptw D) D.R.m)}
    {Pr : ∀ (M : DSModel D.sp.X' (parB (Ptw D) D.R.m)) (c : CoefA D.sp.X') (cv : ∀ i, CoefA (Vc D i)),
      (c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) → Prop}
    (h : Seed3AtNTM D A3 Ks F ψ L MW eG MX Pr) :
    ∃ R : RealDat3 D A3 Ks, R.toRealDat.Pre0 F.lv2 ∧ R.IsInert ∧ R.AllPlaces ∧
      (R.toRealDat.toLevCh = L ∧ R.toRealDat.ψ = ψ ∧ R.toRealDat.MW = MW ∧ HEq R.toRealDat.eG eG ∧ R.toRealDat.MX = MX ∧
        Pr R.toRealDat.MX R.toRealDat.cX R.toRealDat.cV R.toRealDat.prX) := by
  obtain ⟨R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨R, h7, h8, h9, h1, h2, h3, h4, h5, h6⟩
end Formalism.IndefR.Seed
