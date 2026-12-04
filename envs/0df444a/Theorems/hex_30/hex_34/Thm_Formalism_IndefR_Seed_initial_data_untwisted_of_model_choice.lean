-- Prove2me | Theorems.hex_30.hex_34.Thm_Formalism_IndefR_Seed_initial_data_untwisted_of_model_choice
-- name    : Formalism.IndefR.Seed.initial_data_untwisted_of_model_choice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:36:00.957236+00:00
-- url     : https://prove2.me/theorems/3034cb15-fcac-59e0-a6fb-4febe80fc9c7
-- title:
--   Seed: initial data untwisted of model choice
-- statement:
--   The Seed construction uses the initial data untwisted of model choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L313-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L313-L398

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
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

theorem Formalism.IndefR.Seed.initial_data_untwisted_of_model_choice (L : LevCh D T) (F : Face3 D A3) (hL : L.Is A3.A.μ0) (eG : G ≃* G0 L.Pg D.R.r) (hrec : RecL A3 L eG)
    (hlev : LevelsL A3 L eG F.lv2) (MX : DSModel D.sp.X' (parB (Ptw D) D.R.m))
    (Pr : ∀ (M : DSModel D.sp.X' (parB (Ptw D) D.R.m)) (c : CoefA D.sp.X') (cv : ∀ i, CoefA (Vc D i)),
      (c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) → Prop)
    (hB : BrgAtX A3 L MX Pr)
    (hY : ModY D) (MW : ∀ i σ, DSModel (Wc D i) (parAt (Wc D i) σ)) (hMW : ModWAt (D := D) (sg0 D A3.A) MW) (hθ : Eqv.InfFamExists D) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (hV : VPos D) : Seed3AtNTM D A3 Ks F ψ L MW eG MX Pr := by sorry
