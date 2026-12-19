-- Prove2me | Theorems.hex_23.hex_ed.Thm_UpperTheory_V_Lev_flagAb
-- name    : UpperTheory.V.Lev.flagAb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:09:56.846377+00:00
-- url     : https://prove2.me/theorems/23ed0917-38f6-58c0-a46f-2b9255a76b1c
-- title:
--   Lev: flag Ab
-- statement:
--   The Lev construction uses the flag Ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/FlagAb.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/FlagAb.lean#L6-L21

import Definitions.hex_d4.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsCalcP
import Definitions.hex_c6.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FlagWD
import Definitions.hex_ee.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FlagAb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published GlobalTheory.Pst UpperTheory.V UpperTheory.V.W UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Lev.flagAb (hN : GlobalTheory.Mem.LiteralAutomorphy.LitN) {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {n : ℕ} {w : HeightOneSpectrum (𝓞 L)}
    (hw : ((l : ℕ) : 𝓞 L) ∈ w.asIdeal) {A : ValuationSubring Ω} (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion L)ˣ)
    (ha : IsLocalArtin h a) (r : Dec (F := L) A →* GL (Fin n) (Qbar l)) (hr : Continuous r) (hh : Fin n → (L →+* Qbar l) → ℤ)
    (ω : Fin n → (w.adicCompletion L)ˣ →* ℂˣ) (ψ : Fin n → Dec (F := L) A →* (Qbar l)ˣ)
    (hψ : ∀ j, OrdChar ι a (ω j) (hh j) (ψ j)) (hf : W.HasFlag r ψ) {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l L Ω (Dec (F := L) A) O) (hj : GlobalTheory.Pst.Induces Bw) (d : IsdRAt (Loc.PP l) Bw r) :
    Lev.AbW (wdAt (Loc.PP l) ι Bw h hj r) := by sorry
