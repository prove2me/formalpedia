-- Prove2me | Theorems.hex_25.hex_42.Thm_Formalism_L2_Ker_Test_jetAtSplit_ambOf
-- name    : Formalism.L2.Ker.Test.jetAtSplit_ambOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:17:21.871988+00:00
-- url     : https://prove2.me/theorems/2542a382-947e-5c79-b4f9-ba9c66896b69
-- title:
--   Test: jet At Split amb Of
-- statement:
--   The Test construction uses the jet At Split amb Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms.lean#L110-L122

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_cc.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_EmbCInjective
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fe.hex_54.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IntCurveOfScale
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
import Definitions.hex_58.hex_41.Def_Formalism_LocalToGlobal_AlgebraicTheory_LocNormScale
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.AlgTh (KerStd)
open Formalism.L2.Ker.Test
open scoped ComplexConjugate
open IsDedekindDomain

theorem Formalism.L2.Ker.Test.jetAtSplit_ambOf {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
    (hok : s.Ok) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : TaylorLogMetric.IsChi D χ)
    (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (hae : Even a) (hbe : Even b) (hN : IsSdLat N) (hN' : IsSdLat N')
    (hsN : s.StdAtP p N) (hsN' : s.StdAtP p N') (hdisc : ¬ (p : ℤ) ∣ NumberField.discr X.E) (hcD : ∀ τ, ‖ι (cD τ)‖ ≤ 1) (hp : 5 ≤ p)
    (hpd : ¬ p ∣ D.host.d) (hLa : (ambOf s B χ cD : Amb X).LaHyp a b S)
    (π : ℂ) (pE : 𝓞 X.E) (hπ : Formalism.L2.AlgTh.IsQInt D.host.d π) (hππ : π * conj π = (p : ℂ)) (hS : Formalism.L2.AlgTh.SplitS (ambOf s B χ cD) S p π pE)
    (c' : ℕ) (x : HomE X.E a b) (hc' : 0 < c') (hpc : ¬ p ∣ c') (hx : x ∈ divLat c' (homAt S N N')) (m : DVar X.Tau a b →₀ ℕ) :
    ‖ι ((ambOf s B χ cD : Amb X).σ₀ ((ambOf s B χ cD : Amb X).jetK S N N' (p * c') x m))‖ * ‖ι (conj π)‖ ^ m.degree *
      ‖(p : ℂ_[p])‖ ^ (Fintype.card X.Tau * b * a) ≤ 1 := by sorry
