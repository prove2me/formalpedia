-- Prove2me | Theorems.hex_13.hex_58.Thm_Formalism_IndefR_Seed_brgAtP_of_sides
-- name    : Formalism.IndefR.Seed.brgAtP_of_sides
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:40.666143+00:00
-- url     : https://prove2.me/theorems/13584592-9dd7-5b4c-abfa-09e71e87d4dd
-- title:
--   Seed: brg At P of sides
-- statement:
--   The Seed construction uses the brg At P of sides property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeSeed.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeSeed.lean#L47-L62

import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}

theorem Formalism.IndefR.Seed.brgAtP_of_sides (A3 : Formalism.L2.DIV.FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (L : LevCh D T)
    (Pr : ∀ (M : DSModel D.sp.X' (parB (Ptw D) D.R.m)) (c : CoefA D.sp.X') (_cv : ∀ i, CoefA (Vc D i)), (c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) → Prop)
    (h : ∀ eG : G ≃* Formalism.L2.DIV.G0 L.Pg D.R.r, RecL A3 L eG → ∀ θ : InfFam D, IsInfFam θ →
      ∀ MX : DSModel D.sp.X' (parB (Ptw D) D.R.m),
      ∃ (cX : CoefA D.sp.X') (cV : ∀ i, CoefA (Vc D i)) (pl : Pl0 → Pl D.host.E) (Sb : Finset (Pl D.host.E)) (plI : I0 → Pl D.host.E)
        (SF : Finset (HeightOneSpectrum (𝓞 D.host.F))) (prX : cX.W →ₗ[ℂ] SmT MX →ₗ[ℂ] ℂ)
        (RS : ∀ t, Set (RowSideT A3 L cX pl t)) (LS : ∀ i t, Set (LiftSideT A3 L cV pl i t)),
        cX.Is ∧ (∀ i, (cV i).Is) ∧ IsDualPair θ MX cX prX ∧ Pr MX cX cV prX ∧ (∀ t, (RS t).Nonempty) ∧ (∀ i t, (LS i t).Nonempty) ∧
        (D.sp.X'.rank = A3.A.r + D.R.m * A3.A.t ∧ ∀ i : Fin D.R.m, (Vc D i).rank = A3.A.r + A3.A.t) ∧
        ∀ B : BType A3 L cX cV pl, (∀ t, B.R t ∈ RS t) → (∀ i t, B.L i t ∈ LS i t) → BrgL A3 L eG cX cV pl Sb B plI SF) :
    BrgAtP A3 L Pr := by sorry
