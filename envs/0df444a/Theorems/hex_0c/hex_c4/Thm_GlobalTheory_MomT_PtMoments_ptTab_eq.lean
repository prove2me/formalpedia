-- Prove2me | Theorems.hex_0c.hex_c4.Thm_GlobalTheory_MomT_PtMoments_ptTab_eq
-- name    : GlobalTheory.MomT.PtMoments.ptTab_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:58.058402+00:00
-- url     : https://prove2.me/theorems/0cc45455-821b-54ee-a01a-6918824352df
-- title:
--   Pt Moments: pt Tab eq
-- statement:
--   The Pt Moments construction uses the pt Tab eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L327-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L327-L340

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
variable {D : D7} {X : Fields} {s : Seam D X} {a b : ℕ}

theorem GlobalTheory.MomT.PtMoments.ptTab_eq (hs : s.Ok) {ι : X.K →+* ℂ_[p]} (hι : ∀ k, TaylorLogMetric.lamC lam (s.σ₀ k) = ι k) (c : X.Tau → ℂ_[p]) (Ω : ℂ_[p])
    (x : HomE X.E a b) (m : DVar X.Tau a b →₀ ℕ) :
    ptTab ι (fun τ => c τ / Ω) x m = (m.prod fun k n => c k.1 ^ n) *
      (Ω⁻¹ ^ (m.mapDomain fun v => (s.iT v.1, v.2)).degree *
        (m.mapDomain fun v => (s.iT v.1, v.2)).prod fun v n =>
          TaylorLogMetric.lamC lam (TaylorLogMetric.embT D v.1 (D.host.conj (mat s x v.2.1 v.2.2))) ^ n) := by sorry
