-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.cornerGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:54.941848+00:00
-- url     : https://prove2.me/submissions/49f9a1a5-1f3d-4085-81c2-225167c96f04

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {R S : Type} [CommRing R] [CommRing S] {c N : ℕ} {n : Fin c → ℕ}
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution {a : ℕ} (s : R →ₙ+* S) (g : GL (Fin a) R) (i j : Fin a) :
    (cornerGL a s g : Matrix (Fin a) (Fin a) S) i j =
      (1 : Matrix (Fin a) (Fin a) S) i j - s ((1 : Matrix (Fin a) (Fin a) R) i j) + s ((g : Matrix (Fin a) (Fin a) R) i j) :=
  rfl
end PositivityTheory.Rg.Rs.C3.Fl
