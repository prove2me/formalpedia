-- Prove2me | Theorems.hex_38.hex_6f.Thm_ssc_d1_grouped_sample
-- name    : ssc_d1_grouped_sample
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:51.659565+00:00
-- url     : https://prove2.me/theorems/386f3794-3aaa-5788-85ea-b1987fb0119d
-- title:
--   Deformed contraction with the actual partition of vertex ports
-- statement:
--   For a graph whose incident port labels respect its vertex groups, a weighted tile expansion of its rows suffices for the depth-first child identity. The construction supplies the group assignment, the readout bits, and the retained factors.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, the child networks and their descriptions. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments
import Definitions.hex_8a.hex_a8.Def_SscGroupedDeformation
import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

theorem ssc_d1_grouped_sample {R : Type} [CommRing R] {n r l h modes : ℕ} {m : Fin r → Fin r → ℕ}
    (rowSide colSide : Fin n → Fin r) (lv : Fin l → Fin r) (rv : Fin h → Fin r)
    (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n)) (le : Fin l → List Bool → R) (re : Fin h → List Bool → R)
    (leftPorts : ∀ v, ∀ e∈lp v, rowSide e=lv v) (rightPorts : ∀ v, ∀ e∈rp v, colSide e=rv v)
    (W : Fin n → Fin n → R)
    (localValue : ∀ g, Fin (Ssc.D1.portsIn rowSide g).card → Fin (Ssc.D1.localSize rowSide colSide g) → R)
    (coefficient : ∀ g, Fin (Ssc.D1.portsIn rowSide g).card → Ssc.D1.Incoming m g → R)
    (source : Ssc.D1.SourceForms (R:=R) (Ssc.D1.localSize rowSide colSide) m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin modes ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0<p) (precision : (2:R)^p=0)
    (split : ∀ x y g i, (∑ j, W (Ssc.D1.groupedPosition rowSide ⟨g,i⟩) j*(if x j then 1 else 0)) =
      localValue g i (Ssc.D1.packAssignment rowSide colSide (x,y) g) +
        ∑ z : Ssc.D1.Incoming m g, coefficient g i z*((2:R)^(tier g z.1 z.2+1)*
          source g z.1 z.2 (Ssc.D1.packAssignment rowSide colSide (x,y) z.1))) :
    let P := Ssc.D1.groupedRows (fun g => (Ssc.D1.portsIn rowSide g).card)
      (Ssc.D1.retainedEntry rowSide colSide lv rv lp rp le re)
      (Ssc.D1.groupedRead rowSide colSide) localValue coefficient
    Ssc.D1.deformation (Ssc.D1.vertexProduct lp le) (Ssc.D1.vertexProduct rp re) W =
      Ssc.D1.visitExponents (fun acc xs =>
        let code := Ssc.D1.readModeWord p order xs
        acc+(2:R)^(Ssc.D1.codeWeight (fun t s z => tier t s z+1) code)*Finset.univ.prod (Ssc.D1.codedChild P source code))
        (List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0 := by sorry
