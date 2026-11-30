-- Prove2me | Theorems.hex_2c.hex_15.Thm_Formalism_L2_Pj_phi_fraction_base_value
-- name    : Formalism.L2.Pj.phi_fraction_base_value
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:11.543071+00:00
-- url     : https://prove2.me/theorems/2c1510a7-c096-5a51-a1ed-4e64b015074f
-- title:
--   Pj: phi fraction base value
-- statement:
--   The Pj construction uses the phi fraction base value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L150-L154

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) {Ω : Type} [Field Ω] [Algebra B.KO Ω]
  (gF : X.Forms →ₐ[B.KO] Ω) {L : Type} [Field L] [Algebra (Kp X la N) L] (χ : RZs X la N Ω gF w →ₐ[Kp X la N] L)

theorem Formalism.L2.Pj.phi_fraction_base_value (k : ℕ) (F : X.Forms) (hF : emb X la N F ∈ Vw X la N (addL (wt0 D j) wL k)) :
    χ (phiZ X la N Ω gF w (fr0 X la w k ⟨emb X la N F, hF⟩)) =
      χ (CurveLoc.psiZ X la N w gF (gF F)) *
        (χ (algebraMap (RZ X la N Ω) (RZs X la N Ω gF w) (rzMap X la N Ω gF (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0))))⁻¹ ^ k := by sorry
