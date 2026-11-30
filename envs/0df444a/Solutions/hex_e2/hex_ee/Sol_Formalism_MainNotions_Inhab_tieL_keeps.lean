-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tieL_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:52.621668+00:00
-- url     : https://prove2.me/submissions/774b4189-1a43-43d4-aabf-3736446e9921

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (Cr : ℝ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution :
    (tieL L0 X0 K Cr len hw hg hu).sc = L0.sc ∧ (tieL L0 X0 K Cr len hw hg hu).aT = L0.aT ∧
    (tieL L0 X0 K Cr len hw hg hu).bT = L0.bT ∧ (tieL L0 X0 K Cr len hw hg hu).etaSz = L0.etaSz ∧
    (tieL L0 X0 K Cr len hw hg hu).Sc = L0.Sc ∧ (tieL L0 X0 K Cr len hw hg hu).Cc = L0.Cc ∧
    (tieL L0 X0 K Cr len hw hg hu).Ct = L0.Ct ∧ (tieL L0 X0 K Cr len hw hg hu).CGam = L0.CGam ∧
    (tieL L0 X0 K Cr len hw hg hu).de2 = L0.de2 ∧ (tieL L0 X0 K Cr len hw hg hu).j0 = L0.j0 ∧
    (tieL L0 X0 K Cr len hw hg hu).F = Fval L0 ∧ (tieL L0 X0 K Cr len hw hg hu).E = L0.E ∧
    (tieL L0 X0 K Cr len hw hg hu).NuLat = L0.NuLat ∧ (tieL L0 X0 K Cr len hw hg hu).LaG = G.La K L0.sc ∧
    (tieL L0 X0 K Cr len hw hg hu).lenMN = len ∧
    (tieX L0 X0 K Cr len hw hg hu).bs = X0.bs ∧ (tieX L0 X0 K Cr len hw hg hu).off = X0.off ∧
    (tieX L0 X0 K Cr len hw hg hu).kapI = X0.kapI ∧ (tieX L0 X0 K Cr len hw hg hu).ep = X0.ep :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.MainNotions.Inhab
