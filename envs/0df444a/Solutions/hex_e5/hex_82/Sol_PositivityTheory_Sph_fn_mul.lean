-- Prove2me | solution 1 for PositivityTheory.Sph.fn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:47.857589+00:00
-- url     : https://prove2.me/submissions/803948ba-d7ae-40dc-82f8-0317096dad5d

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_83.hex_20.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_e7.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
namespace PositivityTheory.Sph
theorem _root_.solution (L : IsLocRep M ψ om v ω ρ) (hfix : ∀ k ∈ KAt σ W v, ω (1, k) (M.vac v) = M.vac v) (hs : M.vac v ∈ SB _)
    {l₀ : Fn F n d v →ₗ[ℂ] ℂ} {p : UA σ W.J} (hp : p ∈ UAt σ W (evFin F v)) {c : ℂ}
    (hc : ∀ φ ∈ SB _, l₀ (ω (1, p) φ) = c * l₀ φ) {g k : UA σ W.J} (hg : g ∈ UAt σ W (evFin F v)) (hk : k ∈ KAt σ W v) :
    l₀ (ω (1, p * g * k) (M.vac v)) / l₀ (M.vac v) = c * (l₀ (ω (1, g) (M.vac v)) / l₀ (M.vac v)) := by
  rw [L.mulW (mul_mem_UAt hp hg) hk.1 hs, hfix k hk, L.mulW hp hg hs, hc _ (L.pres 1 (one_mem_UAt X v) g hg _ hs),
    mul_div_assoc]
end PositivityTheory.Sph
