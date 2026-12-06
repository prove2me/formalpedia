-- Prove2me | Theorems.hex_2c.hex_1a.Thm_GlobalTheory_TopLaw_xiTop_law
-- name    : GlobalTheory.TopLaw.xiTop_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:21:49.18849+00:00
-- url     : https://prove2.me/theorems/2c1aa685-a676-5c68-b63e-35d184034716
-- title:
--   Top Law: xi Top law
-- statement:
--   The Top Law construction uses the xi Top law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulCompSmul.lean#L254-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulCompSmul.lean#L254-L292

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_b3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopInvariant
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopSource
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetGen
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}

theorem GlobalTheory.TopLaw.xiTop_law {u : Pr.Word} {b : L.β (m2 + 1)} {Pl : LevFam X.E X.K R.r Pr.vGs} (c : TopDepth R cst.M) (hX : X.Ok) (hPr : Pr.Ok)
    (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst G m2)
    (hlev : (cst.sharp = false ∧ Pl = rP0 Ch) ∨ (cst.sharp = true ∧ Pl = rPsymF Ch))
    {γ : UF X.E (R.N (m2 + 1))} {γ' : UF X.E (R.N R.m)} {p q : ChPt (R := R) sel mu u (m2 + 1)} {p' q' : TopPt R sel mu u}
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hp1 : Y ∈ ybSet sel mu cst p.deco.1.N) (hp2 : (fun v => γ.1 v) '' Y ∈ ybSet sel mu cst q.deco.1.N)
    {κ : GLQ X.E (R.N (m2 + 1)) (rowSG Pr sel mu)} {κ' : GLQ X.E (R.N R.m) (rowSG Pr sel mu)} {a a' : rowSG Pr sel mu → X.Kˣ}
    (hκ : ∀ P, frsF sel mu q P = γ.1 * (frsF sel mu p P * ((κ P)⁻¹).1))
    (hκ' : ∀ P, frsF sel mu q' P = γ'.1 * (frsF sel mu p' P * ((κ' P)⁻¹).1))
    (ha : ∀ P, LevAt (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b) P (κ P) (a P))
    (ha' : ∀ P, LevAt (topLevG Ch Pl) (topLevQ R sel mu c.pos) P (κ' P) (a' P)) (x : HomE X.E (R.N (m2 + 1)) (R.N R.m))
    (e0 : phiT X.K q.deco.1 q'.deco.1 (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = phiT X.K p.deco.1 p'.deco.1 x) :
    XiTop Ch sel mu cst m2 q ((fun v => γ.1 v) '' Y) q' (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) *
        ∏ P : rowSG Pr sel mu, (rhoS Ch sel mu (m2 + 1) P ((LinearEquiv.det (κ⁻¹ P).1 : X.Eˣ) : X.E) *
          rhoT Ch sel mu (m2 + 1) P ((LinearEquiv.det (κ'⁻¹ P).1 : X.Eˣ) : X.E)) =
      (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K) * XiTop Ch sel mu cst m2 p Y p' x := by sorry
